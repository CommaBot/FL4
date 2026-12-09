/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C4: FL4's event stage, `fl4CallKernel` and the system-call entry with the four cap classes**.
`ConfFl4EventX` on `XflevInvPre2` (`ConfFl4Inv2X`): under `XflevEvPre2`, `fl4HandleEvent rep` has the outcomes of `handleEvent`
(`xc4fl_event_eq`), so the event stage respects the equivalence (`xc4fl_stage_rr`). `xc4fl_callKernel_rr` and `xc4fl_entry_rr` take the
exit stage (`schedule`, `activateThread` after the timers) as a hypothesis `hX` on the states after the firing sequence, so that
`scheduleX_rr2` can be plugged in; `xc4fl_callKernel_rr_std` instantiates it with `xfl_callKernel_rr`'s own premises.
[S] `XflevEvPre2`, `EventPreX`, both runs fire the same timer sequence. [P] `X86HwP`. No [J]/[W].
-/
import Fl4Proofs.P4.ConfFl4Inv2X
import Fl4Proofs.P4.ConfFl4EntryX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec
open Classical

variable {L : Type} [HasIoAbs L]

/-- [S] An invocation through the register `reg`. -/
def XflevRegPre2 (calling firstPhase : Bool) (reg : Register) (σ : State DetExt) : Prop :=
  ∀ cptr s, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) σ).1 → XflevInvPre2 calling firstPhase cptr s

/-- [S] Per system call. -/
def XflevCallPre2 (σ : State DetExt) : Syscall → Prop
  | .sysSend => XflevRegPre2 false false cap_register σ
  | .sysNBSend => XflevRegPre2 false false cap_register σ
  | .sysCall => XflevRegPre2 true false cap_register σ
  | .sysReplyRecv => XflevRegPre2 false true replyRegister σ
  | .sysNBSendRecv => XflevRegPre2 false true nbsendRecvDest σ
  | .sysNBSendWait => XflevRegPre2 false true replyRegister σ
  | _ => True

/-- [S] Per event. -/
def XflevEvPre2 (σ : State DetExt) : Event → Prop
  | .syscallEvent call => ∀ s1, ((), s1) ∈ ((updateTimeStamp : SMonad DetExt Unit) σ).1 →
      ∀ s2, (true, s2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) s1).1 → XflevCallPre2 s2 call
  | _ => True

theorem xc4fl_invReg {rep calling blocking canDonate firstPhase : Bool} {reg : Register} {σ : State DetExt}
    (h : XflevRegPre2 calling firstPhase reg σ) (k k' : Unit → PMonad DetExt Unit)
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
  exact xflev_bindE (xc4fl_inv_eq (h cptr s m)) (fun _ s' _ => hk s')

theorem xc4fl_inv1 {rep calling blocking canDonate firstPhase : Bool} {reg : Register} {σ : State DetExt}
    (h : XflevRegPre2 calling firstPhase reg σ) :
    ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        fl4HandleInvocationR rep calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 =
      ((NonDetE.liftE (getCapReg reg) >>= fun cptr =>
        handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) σ).1 := by
  refine xflev_bindE rfl (fun cptr s hc => ?_)
  obtain ⟨w, hw, e⟩ := xflev_liftE_mem.mp hc
  have m : (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) σ).1 := by
    rw [Except.ok.inj (Prod.mk.inj e).1, (Prod.mk.inj e).2]
    exact hw
  exact xc4fl_inv_eq (h cptr s m)

theorem xc4fl_sys_eq {rep : Bool} {call : Syscall} {σ : State DetExt} (h : XflevCallPre2 σ call) :
    ((fl4HandleSyscall rep call : PMonad DetExt Unit) σ).1 = ((sysBodyX call) σ).1 := by
  cases call with
  | sysSend => exact xc4fl_inv1 h
  | sysNBSend => exact xc4fl_inv1 h
  | sysCall => exact xc4fl_inv1 h
  | sysReplyRecv => exact xc4fl_invReg h _ _ (fun _ => rfl)
  | sysNBSendRecv => exact xc4fl_invReg h _ _ (fun _ => rfl)
  | sysNBSendWait => exact xc4fl_invReg h _ _ (fun _ => rfl)
  | sysRecv => rfl
  | sysYield => rfl
  | sysWait => rfl
  | sysNBWait => rfl
  | sysNBRecv => rfl

/-- **FL4's event handler has the outcomes of l4v's.** -/
theorem xc4fl_event_eq {rep : Bool} {ev : Event} {σ : State DetExt} (h : XflevEvPre2 σ ev) :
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
      exact xc4fl_sys_eq (h s1 m1 s2 m2)
    · rfl
  | unknownSyscall n => rfl
  | userLevelFault a b => rfl
  | vmFaultEvent f => rfl
  | interrupt => rfl
  | hypervisorEvent t => rfl

theorem xc4fl_stage_eq {rep : Bool} {ev : Event} {σ : State DetExt} (h : XflevEvPre2 σ ev) :
    (xflEv rep ev σ).1 = (evStageX ev σ).1 := by
  have k : ∀ m m' : PMonad DetExt Unit, (m σ).1 = (m' σ).1 →
      ((ExceptT.run (NonDetE.handleE m (fun _ => (withoutPreemption preemptionPath : PMonad DetExt Unit)))
        : SMonad DetExt (Except Unit Unit)) σ).1 =
      ((ExceptT.run (NonDetE.handleE m' (fun _ => (withoutPreemption preemptionPath : PMonad DetExt Unit)))
        : SMonad DetExt (Except Unit Unit)) σ).1 := fun m m' e => by
    unfold NonDetE.handleE
    simp only [ExceptT.run_mk]
    exact xflev_bind e (fun _ _ => rfl)
  exact k _ _ (xc4fl_event_eq h)

/-- **The event stage of `fl4CallKernel` respects the equivalence.** -/
theorem xc4fl_stage_rr [X86HwP] {aag : PASX L} {l : L} {rep : Bool} {ev : Event} {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (h : EventPreX aag l s t ev) (hs : XflevEvPre2 s ev)
    (ht : XflevEvPre2 t ev) :
    ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2 := by
  rw [xc4fl_stage_eq hs, xc4fl_stage_eq ht]
  exact event_rrX hI hA h


theorem xc4fl_callKernel_rr [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (ev : Event) (tr : List (Option (ObjRef × Badge)))
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (h : EventPreX aag l s t ev)
    (hs : XflevEvPre2 s ev) (ht : XflevEvPre2 t ev)
    (hOk : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, XflOk aag l tr x.2 y.2)
    (hX : ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ReadsEquivX aag u v → AffectsEquivX aag l u v → ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2) :
    ∀ x ∈ (xflEv rep ev s).1, ∀ y ∈ (xflEv rep ev t).1, ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v →
      ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2 := by
  intro x hx y hy u v hu hv a ha b hb
  obtain ⟨I, A⟩ := xc4fl_stage_rr hI hA h hs ht x hx y hy
  obtain ⟨I', A'⟩ := xfl_fires_rr aag l tr I A (hOk x hx y hy) hu hv
  exact hX x hx y hy u v hu hv I' A' a ha b hb

/-- **The system-call entry**: `xc4fl_callKernel_rr` on the written states. -/
theorem xc4fl_entry_rr [X86HwP] (aag : PASX L) (l : L) (rep : Bool) (c : Syscall) (tr : List (Option (ObjRef × Badge)))
    {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (hc : aag.canRead s.curThread)
    {tc : Tcb} (ks : s.kheap s.curThread = some (.tcb tc))
    (h : EventPreX aag l (xflevIP s tc) (xflevIP t tc) (.syscallEvent c))
    (hs : XflevEvPre2 (xflevIP s tc) (.syscallEvent c)) (ht : XflevEvPre2 (xflevIP t tc) (.syscallEvent c))
    (hOk : ∀ x ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ y ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1,
      XflOk aag l tr x.2 y.2)
    (hX : ∀ x ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ y ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1,
      ∀ u v, XflFires tr x.2 u → XflFires tr y.2 v → ReadsEquivX aag u v → AffectsEquivX aag l u v →
      ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2) :
    ∀ e ∈ (xflEv rep (.syscallEvent c) (xflevIP s tc)).1, ∀ f ∈ (xflEv rep (.syscallEvent c) (xflevIP t tc)).1,
      ∀ u v, XflFires tr e.2 u → XflFires tr f.2 v → ∀ a ∈ ((xflExit) u).1, ∀ b ∈ ((xflExit) v).1, KernOutX aag l a.2 b.2 := by
  obtain ⟨-, I, A⟩ := xflev_ip_rr aag l hI hA hc ks
  exact xc4fl_callKernel_rr aag l rep _ tr I A h hs ht hOk hX

end Fl4Proofs.P4
