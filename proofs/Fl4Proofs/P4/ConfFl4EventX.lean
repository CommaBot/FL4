/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: FL4's event stage and `fl4CallKernel` without the `hE` hypothesis**. Under
`XflevEvPre`, `fl4HandleEvent rep` has the outcomes of `handleEvent` (`xflev_event_eq`), so the event stage's relation follows
from `event_rrX`, and `xflev_callKernel_rr` is `xfl_callKernel_rr` with `hE` discharged.

[S] `XflevEvPre` (system calls that invoke: `XflevInvPre`, so no Thread, Untyped, IRQControl or arch cap), `EventPreX`, and the
premises of `xfl_callKernel_rr` (both runs fire the same timer sequence). [P] `X86HwP`; `FaultAddrAgreeX` inside `EventPreX` for
`vmFaultEvent`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfFl4InvX
import Fl4Proofs.P4.ConfSyscallKernelX
import Fl4Proofs.P4.ConfFl4TopKernelX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- [S] An invocation through the register `reg`. -/
def XflevRegPre (calling firstPhase : Bool) (reg : Register) (σ : State DetExt) : Prop :=
  ∀ cptr s, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) σ).1 → XflevInvPre calling firstPhase cptr s

/-- [S] Per system call: nothing for the calls that only receive or yield. -/
def XflevCallPre (σ : State DetExt) : Syscall → Prop
  | .sysSend => XflevRegPre false false cap_register σ
  | .sysNBSend => XflevRegPre false false cap_register σ
  | .sysCall => XflevRegPre true false cap_register σ
  | .sysReplyRecv => XflevRegPre false true replyRegister σ
  | .sysNBSendRecv => XflevRegPre false true nbsendRecvDest σ
  | .sysNBSendWait => XflevRegPre false true replyRegister σ
  | _ => True

/-- [S] Per event, on the states the system call dispatches from. -/
def XflevEvPre (σ : State DetExt) : Event → Prop
  | .syscallEvent call => ∀ s1, ((), s1) ∈ ((updateTimeStamp : SMonad DetExt Unit) σ).1 →
      ∀ s2, (true, s2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) s1).1 → XflevCallPre s2 call
  | _ => True

theorem xflev_invReg {rep calling blocking canDonate firstPhase : Bool} {reg : Register} {σ : State DetExt}
    (h : XflevRegPre calling firstPhase reg σ) (k k' : Unit → PMonad DetExt Unit)
    (hk : ∀ s, (k () s).1 = (k' () s).1) :
    ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr >>= k : PMonad DetExt Unit) σ).1 =
      ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        handleInvocation calling blocking canDonate firstPhase cptr >>= k' : PMonad DetExt Unit) σ).1 := by
  refine xflev_bindE rfl (fun cptr s hc => ?_)
  obtain ⟨w, hw, e⟩ := xflev_liftE_mem.mp hc
  have m : (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) σ).1 := by
    rw [Except.ok.inj (Prod.mk.inj e).1, (Prod.mk.inj e).2]
    exact hw
  exact xflev_bindE (xflev_inv_eq (h cptr s m)) (fun _ s' _ => hk s')

theorem xflev_inv1 {rep calling blocking canDonate firstPhase : Bool} {reg : Register} {σ : State DetExt}
    (h : XflevRegPre calling firstPhase reg σ) :
    ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 =
      ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 := by
  refine xflev_bindE rfl (fun cptr s hc => ?_)
  obtain ⟨w, hw, e⟩ := xflev_liftE_mem.mp hc
  have m : (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) σ).1 := by
    rw [Except.ok.inj (Prod.mk.inj e).1, (Prod.mk.inj e).2]
    exact hw
  exact xflev_inv_eq (h cptr s m)

theorem xflev_sys_eq {rep : Bool} {call : Syscall} {σ : State DetExt} (h : XflevCallPre σ call) :
    ((fl4HandleSyscall rep call : PMonad DetExt Unit) σ).1 = ((sysBodyX call) σ).1 := by
  cases call with
  | sysSend => exact xflev_inv1 h
  | sysNBSend => exact xflev_inv1 h
  | sysCall => exact xflev_inv1 h
  | sysReplyRecv => exact xflev_invReg h _ _ (fun _ => rfl)
  | sysNBSendRecv => exact xflev_invReg h _ _ (fun _ => rfl)
  | sysNBSendWait => exact xflev_invReg h _ _ (fun _ => rfl)
  | sysRecv => rfl
  | sysYield => rfl
  | sysWait => rfl
  | sysNBWait => rfl
  | sysNBRecv => rfl

/-- **FL4's event handler has the outcomes of l4v's.** -/
theorem xflev_event_eq {rep : Bool} {ev : Event} {σ : State DetExt} (h : XflevEvPre σ ev) :
    ((fl4HandleEvent rep ev : PMonad DetExt Unit) σ).1 = ((handleEvent ev : PMonad DetExt Unit) σ).1 := by
  cases ev with
  | syscallEvent call =>
    rw [handleEvent_sysX]
    show ((NonDetE.liftE updateTimeStamp >>= fun _ => NonDetE.liftE checkBudgetRestart >>= fun restart =>
      NonDetE.whenE restart (fl4HandleSyscall rep call) : PMonad DetExt Unit) σ).1 = _
    refine xflev_bindE rfl (fun _ s1 h1 => ?_)
    refine xflev_bindE rfl (fun restart s2 h2 => ?_)
    obtain ⟨w1, hw1, e1⟩ := xflev_liftE_mem.mp h1
    obtain ⟨w2, hw2, e2⟩ := xflev_liftE_mem.mp h2
    unfold NonDetE.whenE
    split_ifs with hr
    · have m1 : ((), s1) ∈ ((updateTimeStamp : SMonad DetExt Unit) σ).1 := by
        rw [(Prod.mk.inj e1).2]
        exact hw1
      have m2 : (true, s2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) s1).1 := by
        have a : restart = w2.1 := Except.ok.inj (Prod.mk.inj e2).1
        rw [← hr, a, (Prod.mk.inj e2).2]
        exact hw2
      exact xflev_sys_eq (h s1 m1 s2 m2)
    · rfl
  | unknownSyscall n => rfl
  | userLevelFault a b => rfl
  | vmFaultEvent f => rfl
  | interrupt => rfl
  | hypervisorEvent t => rfl

theorem xflev_stage_eq {rep : Bool} {ev : Event} {σ : State DetExt} (h : XflevEvPre σ ev) :
    (xflEv rep ev σ).1 = (evStageX ev σ).1 := by
  have k : ∀ m m' : PMonad DetExt Unit, (m σ).1 = (m' σ).1 →
      ((ExceptT.run (NonDetE.handleE m (fun _ => (withoutPreemption preemptionPath : PMonad DetExt Unit)))
        : SMonad DetExt (Except Unit Unit)) σ).1 =
      ((ExceptT.run (NonDetE.handleE m' (fun _ => (withoutPreemption preemptionPath : PMonad DetExt Unit)))
        : SMonad DetExt (Except Unit Unit)) σ).1 := fun m m' e => by
    unfold NonDetE.handleE
    simp only [ExceptT.run_mk]
    exact xflev_bind e (fun _ _ => rfl)
  exact k _ _ (xflev_event_eq h)

/-- **The event stage of `fl4CallKernel` respects the equivalence.** -/
theorem xflev_stage_rr [X86HwP] {aag : PASX L} {l : L} {rep : Bool} {ev : Event} {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (h : EventPreX aag l s t ev) (hs : XflevEvPre s ev)
    (ht : XflevEvPre t ev) :
    ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  rw [xflev_stage_eq hs, xflev_stage_eq ht]
  exact event_rrX hI hA h

/-- **`fl4CallKernel` along a common firing sequence, from the entry pair.** -/
theorem xflev_callKernel_rr [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (ev : Event) (tr : List (Option (ObjRef × Badge)))
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (h : EventPreX aag l s t ev)
    (hs : XflevEvPre s ev) (ht : XflevEvPre t ev)
    (hOk : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, XflOk aag l tr x.2 y.2)
    (hAw : ∀ x ∈ (xflEv rep ev s).1, ∀ u, XflFires tr x.2 u → AwInvX aag l u)
    (hAwT : ∀ y ∈ (xflEv rep ev t).1, ∀ v, XflFires tr y.2 v → AwInvX aag l v)
    (hd : aag.DomainsDistinct) (hcls : ∀ d, aag.canReadDomain d ∨ DomSilX aag l d)
    (hChk : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1, ChkPreX aag l a.2 b.2)
    (hArm : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1,
      ∀ a' ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1, ∀ b' ∈ ((checkDomainTime : SMonad DetExt Unit) b.2).1,
      ArmSwPreX aag l a'.2 b'.2)
    (hSc : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((awaken : SMonad DetExt Unit) u).1, ∀ b ∈ ((awaken : SMonad DetExt Unit) v).1,
      ∀ a' ∈ ((checkDomainTime : SMonad DetExt Unit) a.2).1, ∀ b' ∈ ((checkDomainTime : SMonad DetExt Unit) b.2).1,
      ∀ z ∈ (armK (fun _ => pure ()) a'.2.curThread (schedulable a'.2.curThread a'.2) a'.2.schedulerAction a'.2).1,
      ∀ z' ∈ (armK (fun _ => pure ()) b'.2.curThread (schedulable b'.2.curThread b'.2) b'.2.schedulerAction b'.2).1,
      ScPreX aag l z.2 z'.2)
    (hAct : ∀ x ∈ (xflEv rep ev s).1, ∀ u, XflFires tr x.2 u → ∀ z ∈ ((schedule : SMonad DetExt Unit) u).1, ActOneX aag z.2)
    (hActT : ∀ y ∈ (xflEv rep ev t).1, ∀ v, XflFires tr y.2 v → ∀ z ∈ ((schedule : SMonad DetExt Unit) v).1, ActOneX aag z.2) :
    ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2 :=
  xfl_callKernel_rr aag l rep ev tr (xflev_stage_rr hI hA h hs ht) hOk hAw hAwT hd hcls hChk hArm hSc hAct hActT

end

end Fl4Proofs.P4
