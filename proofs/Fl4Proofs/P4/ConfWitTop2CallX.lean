/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 Wave 2: the `Call` witness**: `Call` on the notification cap of `ConfWitSyscallX1` (lookup,
decode, `sendSignal`, the reply to the caller, `running`), through `callKernel_event_rr2`. No premises beyond [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfWitTop2CloseX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

/-- The caller after the reply: `running`, with the reply's registers. -/
def xwtop2_y : Tcb := { rfkT3 xwsy_tcbR 0 [] with tcbState := .running }
def xwtop2_cfin (b : Bool) : State DetExt := updK (rfkSX (xwsy_s2 b) xwp_t1 xwsy_tcbR 0 []) xwp_t1 (.tcb xwtop2_y)

/-- Registers and `running` / `restart` aside, the calling thread's TCB stays admissible. -/
theorem xwtop2_okT (a : ArchTcb) (st : ThreadState) (h : st = .running ∨ st = .restart) :
    xws_Ok xwp_t1 (.tcb { xwsy_tcb with tcbArch := a, tcbState := st }) := by
  have a1 : wAagSX.objAbs xwp_t1 = ExL.lo := xwp_lo (by decide)
  have a2 : wAagSX.objAbs xwp_s1 = ExL.lo := xwp_lo (by decide)
  have a3 : wAagSX.objAbs xwp_n1 = ExL.lo := xwp_lo (by decide)
  have o : xws_Ok xwp_t1 (.tcb xwsy_tcb) := ⟨xws_t1Ok.1, fun i c e => xws_t1Ok.2 i c e⟩
  refine ⟨?_, fun i c e => o.2 i c e⟩
  rcases h with rfl | rfl <;> simp [xww_ObjL, xwsy_tcb, xww_tcb, defaultTcb, tcbStToAuth, xwp_domLo, a1, a2, a3]

theorem xwtop2_s2ok (b : Bool) : ∀ p ko, (xwsy_s2 b).kheap p = some ko → xws_Ok p ko := by
  have n : xws_Ok xwp_n1 (.notification xwsy_nt) := ⟨fun s h => (by cases h), fun i c e => (by cases e)⟩
  exact xwsy_okUpd (σ := xwsy_s1 b) (xwsy_okUpd (σ := xwsy_e0 b) (fun _ _ h => xwsy_ok b h)
    (xwtop2_okT xwsy_tcb.tcbArch .restart (Or.inr rfl))) n

theorem xwtop2_fin (b : Bool) : XwtopFin xwtop2_y (xwtop2_cfin b) := by
  have ok : ∀ p ko, (xwtop2_cfin b).kheap p = some ko → xws_Ok p ko :=
    xwsy_okUpd (σ := rfkSX (xwsy_s2 b) xwp_t1 xwsy_tcbR 0 [])
      (xwsy_okUpd (σ := updK (updK (xwsy_s2 b) xwp_t1 (.tcb (rfkT1 xwsy_tcbR))) xwp_t1 (.tcb (rfkT2 xwsy_tcbR [])))
        (xwsy_okUpd (σ := updK (xwsy_s2 b) xwp_t1 (.tcb (rfkT1 xwsy_tcbR)))
          (xwsy_okUpd (σ := xwsy_s2 b) (xwtop2_s2ok b) (xwtop2_okT (rfkT1 xwsy_tcbR).tcbArch .restart (Or.inr rfl)))
          (xwtop2_okT (rfkT2 xwsy_tcbR []).tcbArch .restart (Or.inr rfl)))
        (xwtop2_okT (rfkT3 xwsy_tcbR 0 []).tcbArch .restart (Or.inr rfl)))
      (xwtop2_okT (rfkT3 xwsy_tcbR 0 []).tcbArch .running (Or.inl rfl))
  have ks : (xwtop2_cfin b).kheap xwp_s1 = some (.schedContext xwsy_sc 0) := by
    show Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (xwsy_e0 b).kheap
      xwp_t1 (some (KernelObject.tcb xwsy_tcbR))) xwp_n1 (some (KernelObject.notification xwsy_nt)))
      xwp_t1 (some (KernelObject.tcb (rfkT1 xwsy_tcbR)))) xwp_t1 (some (KernelObject.tcb (rfkT2 xwsy_tcbR []))))
      xwp_t1 (some (KernelObject.tcb (rfkT3 xwsy_tcbR 0 [])))) xwp_t1 (some (KernelObject.tcb xwtop2_y)) xwp_s1 = _
    rw [Function.update_of_ne xwsy_ne1.1, Function.update_of_ne xwsy_ne1.1, Function.update_of_ne xwsy_ne1.1,
      Function.update_of_ne xwsy_ne1.1, Function.update_of_ne xwsy_ne1.2.2.2, Function.update_of_ne xwsy_ne1.1]
    exact xwsy_ks b
  exact { ok := ok, irqN := rfl, cdt := rfl, arch := rfl, cur := rfl, csc := rfl, kt := by simp [xwtop2_cfin, updK], ks := ks,
          act := rfl, dom := (xwsy_ts b).2, rq := rfl, rdy := fun _ _ => rfl, idle := rfl, timer := rfl }

theorem xwtop2_tail (b : Bool) : (hiTailX xwp_t1 true [] : SMonad DetExt Unit) (xwsy_s2 b) = ({((), xwtop2_cfin b)}, False) := by
  have gs : (getThreadState xwp_t1 : SMonad DetExt ThreadState) (xwsy_s2 b) = ({(.restart, xwsy_s2 b)}, False) :=
    threadGet_eq _ (xwsy_k1s2 b)
  unfold hiTailX
  rw [nd_bind_one gs]
  dsimp only
  unfold NonDet.when
  rw [if_pos rfl, nd_bind_one (replyFromKernel_eqX (xwsy_k1s2 b) rfl 0 [])]
  have k3 : (rfkSX (xwsy_s2 b) xwp_t1 xwsy_tcbR 0 []).kheap xwp_t1 = some (.tcb (rfkT3 xwsy_tcbR 0 [])) := by simp [rfkSX]
  rw [setThreadState_eq .running k3]
  have e : stsAct (xwtop2_cfin b) xwp_t1 = xwtop2_cfin b :=
    xwsy_sched (x := xwtop2_y) (xwtop2_fin b).kt (xwtop2_fin b).ks rfl rfl rfl
  exact congrArg (fun s => ({((), s)}, False)) e

theorem xwtop2_front (b : Bool) : (frontX xwp_t1 xwsy_cref xwsy_mi : FMonad DetExt _) (xwsy_e0 b)
    = ({(Except.ok (xwsy_slot, xwsy_cap, [], none), xwsy_e0 b)}, False) := by
  have k : (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) := xwsy_k1 b
  have look : (capFaultOnFailure (ofBl xwsy_cref) false (lookupCapAndSlot xwp_t1 xwsy_cref) : FMonad DetExt (Cap × CslotPtr))
      (xwsy_e0 b) = ({(Except.ok (xwsy_cap, xwsy_slot), xwsy_e0 b)}, False) := by
    unfold capFaultOnFailure NonDetE.handleE
    show (NonDet.bind (lookupCapAndSlot xwp_t1 xwsy_cref : LFMonad DetExt (Cap × CslotPtr)) _) (xwsy_e0 b) = _
    rw [nd_bind_one' (xwsy_look b)]
    rfl
  have buf : (lookupIpcBuffer false xwp_t1 : SMonad DetExt (Option ObjRef)) (xwsy_e0 b) = ({(none, xwsy_e0 b)}, False) :=
    lookupIpcBuffer_eq k false
  unfold frontX
  rw [hiOkEX look]
  dsimp only
  rw [hiOkEX (hiLiftX buf), extraCaps_noneX,
    hiOkEX (show (NonDetE.returnOk [] : FMonad DetExt (List (Cap × CslotPtr))) (xwsy_e0 b) = ({(Except.ok [], xwsy_e0 b)}, False) from rfl)]
  rfl

theorem xwtop2_dec (b : Bool) : (decStepX false xwsy_cref xwp_t1 xwsy_mi (xwsy_slot, xwsy_cap, [], none) : SEMonad DetExt Invocation)
    (xwsy_e0 b) = ({(Except.ok (.invokeNotification xwp_n1 0), xwsy_e0 b)}, False) := by
  have k : (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) := xwsy_k1 b
  have mrs : (getMrs xwp_t1 none xwsy_mi : SMonad DetExt (List Message)) (xwsy_e0 b) = ({([], xwsy_e0 b)}, False) := by
    rw [getMrs_noneX k]; rfl
  unfold decStepX
  dsimp only
  rw [hiOkEX (hiLiftX mrs)]
  unfold decodeInvocation xwsy_cap
  dsimp only
  rw [if_pos (show AllowSend ∈ ({AllowSend} : CapRights) from rfl)]
  rfl

theorem xwtop2_perf (b : Bool) : (performInvocation true true true (.invokeNotification xwp_n1 0) : PMonad DetExt (List Data)) (xwsy_s1 b)
    = ({(Except.ok [], xwsy_s2 b)}, False) := by
  unfold performInvocation withoutPreemption
  dsimp only
  rw [hiOkEX (hiLiftX (xwsy_sig b))]
  rfl

theorem xwtop2_creg (b : Bool) : (getCapReg cap_register : SMonad DetExt CapRef) (xwsy_e0 b) = ({(xwsy_cref, xwsy_e0 b)}, False) :=
  getCapReg_eqX (σ := xwsy_e0 b) (x := xwsy_tcb) (xwsy_k1 b) cap_register

theorem xwtop2_mi (b : Bool) : (getMessageInfo xwp_t1 : SMonad DetExt MessageInfo) (xwsy_e0 b) = ({(xwsy_mi, xwsy_e0 b)}, False) :=
  getMessageInfo_eq (show (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) from xwsy_k1 b)

theorem xwtop2_send (b : Bool) : (handleCall : PMonad DetExt Unit) (xwsy_e0 b) = ({(Except.ok (), xwtop2_cfin b)}, False) := by
  have ct : (NonDet.gets fun s : State DetExt => s.curThread : SMonad DetExt ObjRef) (xwsy_e0 b) = ({(xwp_t1, xwsy_e0 b)}, False) := rfl
  unfold handleCall
  rw [hiOkEX (hiLiftX (xwtop2_creg b)), handleInvocation_eqX, hiOkEX (hiLiftX ct)]
  unfold withoutPreemption
  rw [hiOkEX (hiLiftX (xwtop2_mi b))]
  unfold syscall withoutPreemption
  rw [hiOkEX (a := Except.ok (xwsy_slot, xwsy_cap, [], none)) (s' := xwsy_e0 b)
    (hiLiftX (show (ExceptT.run (frontX xwp_t1 xwsy_cref xwsy_mi : FMonad DetExt _)) (xwsy_e0 b) = _ from xwtop2_front b))]
  dsimp only
  rw [hiOkEX (a := Except.ok (.invokeNotification xwp_n1 0)) (s' := xwsy_e0 b)
    (hiLiftX (show (ExceptT.run (decStepX false xwsy_cref xwp_t1 xwsy_mi (xwsy_slot, xwsy_cap, [], none) : SEMonad DetExt Invocation))
      (xwsy_e0 b) = ({(Except.ok (Invocation.invokeNotification xwp_n1 0), xwsy_e0 b)}, False) from xwtop2_dec b))]
  dsimp only
  unfold finX withoutPreemption
  rw [hiOkEX (hiLiftX (xwsy_sts1 b)), hiOkEX (xwtop2_perf b)]
  exact hiLiftX (xwtop2_tail b)

theorem xwtop2_uniq (b : Bool) : ∀ z ∈ ((handleEvent (.syscallEvent .sysCall) : PMonad DetExt Unit) (xwsy_st b)).1,
    z = (Except.ok (), xwtop2_cfin b) := by
  intro z hz
  rw [handleEvent_sysX] at hz
  obtain ⟨a, ha, h1⟩ := bind_mem (show z ∈ ((NonDet.bind (NonDetE.liftE updateTimeStamp : PMonad DetExt Unit) _) (xwsy_st b)).1 from hz)
  obtain ⟨y, hy, ea⟩ := bind_mem (show a ∈ ((updateTimeStamp >>= fun x => (pure (Except.ok x) : SMonad DetExt (Except Unit Unit))) (xwsy_st b)).1 from ha)
  rw [uts_mem hy] at ea
  rw [show a = (Except.ok (), xwsy_e0 b) from ea] at h1
  obtain ⟨c, hc, h2⟩ := bind_mem (show z ∈ ((NonDet.bind (NonDetE.liftE checkBudgetRestart : PMonad DetExt Bool) _) (xwsy_e0 b)).1 from h1)
  obtain ⟨w, hw, ec⟩ := bind_mem (show c ∈ ((checkBudgetRestart >>= fun x => (pure (Except.ok x) : SMonad DetExt (Except Unit Bool))) (xwsy_e0 b)).1 from hc)
  rw [checkBudgetRestart_suffX (xwsy_suff b) (xwsy_nexp b) hw] at ec
  rw [show c = (Except.ok true, xwsy_e0 b) from ec] at h2
  have h3 : z ∈ ((handleCall : PMonad DetExt Unit) (xwsy_e0 b)).1 := h2
  rw [xwtop2_send] at h3
  exact h3

theorem xwtop2_ev (b : Bool) : (∀ x ∈ (evStageX (.syscallEvent .sysCall) (xwsy_st b)).1, x = (Except.ok (), xwtop2_cfin b)) ∧
    (Except.ok (), xwtop2_cfin b) ∈ (evStageX (.syscallEvent .sysCall) (xwsy_st b)).1 := by
  have ne : ∃ z, z ∈ ((handleEvent (.syscallEvent .sysCall) : PMonad DetExt Unit) (xwsy_st b)).1 := by
    have cb : (true, xwsy_e0 b) ∈ ((checkBudgetRestart : SMonad DetExt Bool) (xwsy_e0 b)).1 := by
      have e : ∃ w, w ∈ ((checkBudgetRestart : SMonad DetExt Bool) (xwsy_e0 b)).1 := by
        unfold checkBudgetRestart
        refine xne_bind ⟨_, xne_checkBudget (xwsy_suff b)⟩ fun a ha => ?_
        rw [checkBudget_suffX (xwsy_suff b) ha, xwsy_nexp]
        refine xne_bind (xne_gets _ _) fun c hc => ?_
        rw [show c = (xwp_t1, xwsy_e0 b) from hc]
        refine xne_bind ⟨(.running, xwsy_e0 b), by
          show _ ∈ ((threadGet Tcb.tcbState xwp_t1 : SMonad DetExt ThreadState) (xwsy_e0 b)).1
          rw [threadGet_eq _ (show (xwsy_e0 b).kheap xwp_t1 = some (.tcb xwsy_tcb) from xwsy_k1 b)]; exact rfl⟩ fun d _ => ?_
        unfold NonDet.when
        rw [if_neg (by simp)]
        exact xne_bind (xne_pure _ _) fun _ _ => xne_pure _ _
      obtain ⟨w, hw⟩ := e
      rw [checkBudgetRestart_suffX (xwsy_suff b) (xwsy_nexp b) hw] at hw
      exact hw
    refine ⟨(Except.ok (), xwtop2_cfin b), ?_⟩
    rw [handleEvent_sysX]
    refine ⟨(Except.ok (), xwsy_e0 b), ⟨((), xwsy_e0 b), xne_uts _, rfl⟩, (Except.ok true, xwsy_e0 b), ⟨(true, xwsy_e0 b), cb, rfl⟩, ?_⟩
    show _ ∈ ((handleCall : PMonad DetExt Unit) (xwsy_e0 b)).1
    rw [xwtop2_send]; exact rfl
  refine ⟨fun x hx => ?_, ?_⟩
  · unfold evStageX NonDetE.handleE at hx
    obtain ⟨z, hz, h⟩ := bind_mem (show x ∈ ((ExceptT.run (handleEvent (.syscallEvent .sysCall) : PMonad DetExt Unit) >>= _) (xwsy_st b)).1 from hx)
    rw [xwtop2_uniq b z hz] at h
    exact h
  · obtain ⟨z, hz⟩ := ne
    rw [xwtop2_uniq b z hz] at hz
    unfold evStageX NonDetE.handleE
    exact ⟨(Except.ok (), xwtop2_cfin b), hz, rfl⟩

theorem xwtop2_pre [X86HwP] : EventPreX wAagSX ExL.lo (xwsy_st false) (xwsy_st true) (.syscallEvent .sysCall) := by
  refine ⟨fun s1 t1 h1 h2 => ?_, fun _ _ h _ => ?_⟩
  swap
  · cases (Prod.mk.inj (xwtop2_uniq false _ h)).1
  rw [(Prod.mk.inj (uts_mem h1)).2, (Prod.mk.inj (uts_mem h2)).2]
  refine ⟨Or.inr ⟨⟨xwp_read (p := xwp_s1) (by decide), xwsy_suff false⟩, xwsy_nexp false⟩, fun s2 t2 g1 g2 => ?_⟩
  rw [(Prod.mk.inj (checkBudgetRestart_suffX (xwsy_suff false) (xwsy_nexp false) g1)).2,
    (Prod.mk.inj (checkBudgetRestart_suffX (xwsy_suff true) (xwsy_nexp true) g2)).2]
  show InvPreX wAagSX ExL.lo true true true false cap_register (xwsy_e0 false) (xwsy_e0 true)
  refine ⟨xwsy_frontPre false, fun cptr hc => ?_⟩
  rw [xwtop2_creg] at hc
  rw [(Prod.mk.inj (Set.mem_singleton_iff.mp hc)).1]
  have mi : ∀ info, (info, xwsy_e0 false) ∈ ((getMessageInfo xwp_t1 : SMonad DetExt MessageInfo) (xwsy_e0 false)).1 → info = xwsy_mi :=
    fun info h => by
      rw [xwtop2_mi] at h
      exact (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1
  have one : ∀ slot cap, (Except.ok (cap, slot), xwsy_e0 false)
      ∈ ((lookupCapAndSlot xwp_t1 xwsy_cref : LFMonad DetExt (Cap × CslotPtr)) (xwsy_e0 false)).1 → cap = xwsy_cap ∧ slot = xwsy_slot :=
    fun slot cap h => by
      rw [xwsy_look] at h
      exact Prod.mk.inj (Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp h)).1)
  have rfk : ∀ b, RfkPreX xwp_t1 (xwsy_e0 b) := fun b => ⟨_, xwsy_k1 b, rfl⟩
  refine { front := xwsy_frontPre false, refT := (xwsy_frontPre true).refined, reply := fun _ => ⟨rfk false, rfk true⟩,
           tail := ⟨xwsy_tcb, xwsy_k1 false, fun sc h => by
             rw [show sc = xwp_s1 from (Option.some.inj h).symm]; exact xwp_read (by decide), fun h => (by cases h)⟩,
           fault := fun info hi f hf => ?_, dec := fun info hi slot cap hl => ?_, perf := fun info hi slot cap oper hl hd s3 t3 r1 r2 => ?_ }
  · rw [mi info hi, show (xwsy_e0 false).curThread = xwp_t1 from rfl, xwtop2_front] at hf
    cases (Prod.mk.inj (Set.mem_singleton_iff.mp hf)).1
  · obtain ⟨rfl, rfl⟩ := one slot cap hl
    rw [mi info hi]
    exact
      { held := ⟨(xwp_lo (p := xws_cn) (by decide)).trans rfl, by
          show capsOfState (xwsy_e0 false) (xws_cn, [false]) = some xwsy_cap
          unfold capsOfState
          rw [show (xwsy_e0 false).kheap xws_cn = some (.cnode 1 xwsy_cs) from xwsy_kc false]
          rfl⟩
        exs := fun c hc => (by cases hc)
        cur := xwp_read (p := xwp_t1) (by decide)
        bound := fun _ _ h => (by cases h)
        fin := ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
        vs := fun _ h => (by cases h) }
  · obtain ⟨rfl, rfl⟩ := one slot cap hl
    rw [mi info hi, show (xwsy_e0 false).curThread = xwp_t1 from rfl, xwtop2_dec] at hd
    rw [show (xwsy_e0 false).curThread = xwp_t1 from rfl, xwsy_sts1] at r1 r2
    rw [Except.ok.inj (Prod.mk.inj (Set.mem_singleton_iff.mp hd)).1, (Prod.mk.inj (Set.mem_singleton_iff.mp r1)).2,
      (Prod.mk.inj (Set.mem_singleton_iff.mp r2)).2]
    have sp : ∀ b, SigPending xwp_n1 (xwsy_s1 b) := fun b => by
      have hn : (xwsy_s1 b).kheap xwp_n1 = some (.notification (xww_ntfn xwp_t1)) := by
        show Function.update (xwsy_e0 b).kheap xwp_t1 (some (KernelObject.tcb xwsy_tcbR)) xwp_n1 = _
        rw [Function.update_of_ne xwsy_ne1.2.1]; exact xwsy_kn b
      exact ⟨_, hn, Or.inr ⟨rfl, Or.inr ⟨xwp_t1, xwsy_tcbR, rfl, by simp [xwsy_s1, updK], rfl⟩⟩⟩
    refine ⟨Or.inl (Arm1X.signal xwp_n1 0 (sp false) (sp true)), fun reply s4 hp => ?_⟩
    rw [xwtop2_perf] at hp
    rw [(Prod.mk.inj (Set.mem_singleton_iff.mp hp)).2]
    exact ⟨xwsy_tcbR, xwsy_k1s2 false, fun sc h => by
      rw [show sc = xwp_s1 from (Option.some.inj h).symm]; exact xwp_read (by decide), fun _ _ => rfl⟩

/-- **The `Call` witness.** -/
theorem xwtop2_call_witness [X86HwP] : PasRefined wAagSX (xwsy_st false) ∧ PasRefined wAagSX (xwsy_st true) ∧
    xwsy_st false ≠ xwsy_st true ∧
    (∃ a, a ∈ ((callKernel (.syscallEvent .sysCall) : SMonad DetExt Unit) (xwsy_st false)).1) ∧
    (∃ c, c ∈ ((callKernel (.syscallEvent .sysCall) : SMonad DetExt Unit) (xwsy_st true)).1) ∧
    ∀ a ∈ ((callKernel (.syscallEvent .sysCall) : SMonad DetExt Unit) (xwsy_st false)).1,
      ∀ c ∈ ((callKernel (.syscallEvent .sysCall) : SMonad DetExt Unit) (xwsy_st true)).1,
      KernOutX wAagSX ExL.lo a.2 c.2 ∧ PasRefined wAagSX a.2 ∧ PasRefined wAagSX c.2 ∧ a.2 ≠ c.2 := by
  have t2 : ∀ b, (xwtop2_cfin b).kheap xwp_t2 = some (.tcb (xaw_t2 0 b)) := fun b => by
    have e : xwp_t2 ≠ xwp_t1 ∧ xwp_t2 ≠ xwp_n1 := by decide
    show Function.update (Function.update (Function.update (Function.update (Function.update (Function.update (xwsy_e0 b).kheap
      xwp_t1 (some (KernelObject.tcb xwsy_tcbR))) xwp_n1 (some (KernelObject.notification xwsy_nt)))
      xwp_t1 (some (KernelObject.tcb (rfkT1 xwsy_tcbR)))) xwp_t1 (some (KernelObject.tcb (rfkT2 xwsy_tcbR []))))
      xwp_t1 (some (KernelObject.tcb (rfkT3 xwsy_tcbR 0 [])))) xwp_t1 (some (KernelObject.tcb xwtop2_y)) xwp_t2 = _
    rw [Function.update_of_ne e.1, Function.update_of_ne e.1, Function.update_of_ne e.1, Function.update_of_ne e.1,
      Function.update_of_ne e.2, Function.update_of_ne e.1]
    exact xwsy_k2 b
  have h2 : (xwtop2_cfin false).kheap xwp_t2 ≠ (xwtop2_cfin true).kheap xwp_t2 := fun h => by
    rw [t2, t2] at h
    simp [xaw_t2, xww_tcb] at h
  have ne : xwsy_st false ≠ xwsy_st true := fun h => h2 (by rw [t2, t2, ← xwsy_k2, ← xwsy_k2, h])
  exact ⟨xwsy_refined false, xwsy_refined true, ne,
    xwtop2_close (.syscallEvent .sysCall) (s := xwsy_st false) (t := xwsy_st true) xwtop2_cfin xwtop2_y xwsy_reads xwsy_affects
      xwtop2_pre xwtop2_fin rfl rfl rfl (fun b => by cases b <;> exact xwtop2_ev _) h2⟩

end

end Fl4Proofs.P4
