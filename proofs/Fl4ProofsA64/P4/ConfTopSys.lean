/-
P4 (DESIGN.md §9), confidentiality **C5 Slice D2a: the `.syscallEvent` arm of `handleEvent`** at `Z = DetExt` (all eleven calls).
-/
import Fl4ProofsA64.P4.ConfPreempt2
import Fl4ProofsA64.P4.ConfBudget
import Fl4ProofsA64.P4.ConfHandleInv
import Fl4ProofsA64.P4.ConfHandleFault
import Fl4ProofsA64.P4.ConfTopRecv

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

variable {L : Type}

/-- Two runs of an exception-monad body: equal results, equivalent states. -/
def ERun {α : Type} (aag : PASA L) (l : L) (m : NonDetE (State DetExt) Unit α) (s t : State DetExt) : Prop :=
  ∀ x ∈ (m s).1, ∀ y ∈ (m t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2

theorem ERun.liftE {α : Type} {aag : PASA L} {l : L} {n : SMonad DetExt α} {s t : State DetExt}
    (hn : ∀ x ∈ (n s).1, ∀ y ∈ (n t).1, x.1 = y.1 ∧ ReadsEquiv aag x.2 y.2 ∧ AffectsEquiv aag l x.2 y.2) :
    ERun aag l (NonDetE.liftE n : NonDetE (State DetExt) Unit α) s t := fun x hx y hy => by
  obtain ⟨a, s1, h1, rfl⟩ := liftE_mem hx
  obtain ⟨b, t1, g1, rfl⟩ := liftE_mem hy
  obtain ⟨e, h2, h3⟩ := hn _ h1 _ g1
  exact ⟨congrArg Except.ok e, h2, h3⟩

theorem ERun.pure {α : Type} {aag : PASA L} {l : L} {s t : State DetExt} (a : α) (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) :
    ERun aag l (Pure.pure a : NonDetE (State DetExt) Unit α) s t := fun x hx y hy => by
  have e1 : x = (Except.ok a, s) := hx
  have e2 : y = (Except.ok a, t) := hy
  rw [e1, e2]; exact ⟨rfl, hI, hA⟩

/-- The context of the invocation arms (`ConfHandleInv`): every performed invocation outside `TopCov2` is covered by `W`. -/
def HwAll (aag : PASA L) (l : L) (W : Invocation → State DetExt → Prop) : Prop :=
  ∀ blocking calling canDonate inv, ¬ TopCov2 aag inv → PerfArm aag l (W inv) (performInvocation blocking calling canDonate inv)

/-- **The precondition of one `getCapReg reg; handleInvocation …` arm**, on the pair (`HiTop` and `DecRel` at the register's cap pointer). -/
def InvPre (aag : PASA L) (l : L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (calling blocking canDonate firstPhase : Bool)
    (reg : Register) (s t : State DetExt) : Prop :=
  TopInv aag s ∧ ∀ cptr, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) s).1 →
    HiTop aag K W blocking calling canDonate firstPhase cptr s ∧ HiTop aag K W blocking calling canDonate firstPhase cptr t ∧
      DecRel aag s.curThread cptr s t

/-- **`getCapReg reg; handleInvocation …`** respects the equivalence. -/
theorem inv_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) {W : Invocation → State DetExt → Prop}
    (hW : HwAll aag l W) (calling blocking canDonate firstPhase : Bool) (reg : Register) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hP : InvPre aag l K W calling blocking canDonate firstPhase reg s t) :
    ERun aag l (do
      let cptr ← NonDetE.liftE (getCapReg reg : SMonad DetExt CapRef)
      handleInvocation calling blocking canDonate firstPhase cptr : NonDetE (State DetExt) Unit Unit) s t := by
  refine err_bind_nd aag l (NdSimE.liftE (getCapReg_sim hI hA hP.1 reg)) hI hA (fun a h1 g1 x hx y hy => ?_)
  obtain ⟨a', s1, h1', e⟩ := liftE_mem h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have ha : a = a' := Except.ok.inj e1
  subst ha
  have es : s1 = s := e2.symm
  subst es
  obtain ⟨hs, ht, hR⟩ := hP.2 a h1'
  exact handleInvocation_rr aag l ctx c W blocking calling canDonate firstPhase a (fun inv h => hW blocking calling canDonate inv h) hI hA hR hs ht x hx y hy

/-- **`withoutPreemption (handleRecv b cr)`** respects the equivalence. -/
theorem recv_rr (aag : PASA L) (l : L) (b cr : Bool) (hnb : cr = true → b = true)
    (hF : ∀ th e, ReadsRespects aag l (fun σ : State DetExt => TopInv aag σ ∧ σ.curThread = th) (handleFault th e)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hs : RecvTop aag b cr s) (ht : RecvTop aag b cr t) :
    ERun aag l (withoutPreemption (handleRecv b cr : SMonad DetExt Unit) : NonDetE (State DetExt) Unit Unit) s t :=
  ERun.liftE fun x hx y hy => handleRecv_rr aag l b cr hnb hF s t hI hA hs ht x hx y hy

/-- **`getCapReg reg; handleInvocation …; withoutPreemption (handleRecv b cr)`** respects the equivalence: the receive's precondition holds after the invocation (single-state, per run). -/
def InvRecvPre (aag : PASA L) (l : L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) (b cr : Bool) (reg : Register) (s t : State DetExt) : Prop :=
  InvPre aag l K W false false true true reg s t ∧
  (∀ cptr, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) s).1 →
    ∀ x ∈ ((handleInvocation false false true true cptr : PMonad DetExt Unit) s).1, x.1 = Except.ok () → RecvTop aag b cr x.2) ∧
  (∀ cptr, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) s).1 →
    ∀ y ∈ ((handleInvocation false false true true cptr : PMonad DetExt Unit) t).1, y.1 = Except.ok () → RecvTop aag b cr y.2)

theorem inv_recv_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) {W : Invocation → State DetExt → Prop}
    (hW : HwAll aag l W) (b cr : Bool) (hnb : cr = true → b = true) (reg : Register)
    (hF : ∀ th e, ReadsRespects aag l (fun σ : State DetExt => TopInv aag σ ∧ σ.curThread = th) (handleFault th e)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hP : InvRecvPre aag l K W b cr reg s t) :
    ERun aag l (do
      let cptr ← NonDetE.liftE (getCapReg reg : SMonad DetExt CapRef)
      handleInvocation false false true true cptr
      withoutPreemption (handleRecv b cr : SMonad DetExt Unit) : NonDetE (State DetExt) Unit Unit) s t := by
  refine err_bind_nd aag l (NdSimE.liftE (getCapReg_sim hI hA hP.1.1 reg)) hI hA (fun a h1 g1 x hx y hy => ?_)
  obtain ⟨a', s1, h1', e⟩ := liftE_mem h1
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  have ha : a = a' := Except.ok.inj e1
  subst ha
  have es : s1 = s := e2.symm
  subst es
  obtain ⟨hs, ht, hR⟩ := hP.1.2 a h1'
  refine err_bind aag l (fun x hx y hy => handleInvocation_rr aag l ctx c W false false true true a (fun inv h => hW false false true inv h) hI hA hR hs ht x hx y hy)
    (fun u s1 t1 hs1 ht1 hI1 hA1 => ?_) x hx y hy
  exact recv_rr aag l b cr hnb hF hI1 hA1 (hP.2.1 a h1' _ hs1 rfl) (hP.2.2 a h1' _ ht1 rfl)

/-- The current thread and scheduling context (single-state): readable, present, the contexts of its switch targets readable. -/
structure CurPre (aag : PASA L) (s : State DetExt) : Prop where
  hp : aag.canRead s.curSc
  hct : aag.canRead s.curThread
  hSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)
  hxt : ∃ xt, s.kheap s.curThread = some (.tcb xt)
  hctsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc
  hsw : SwOk aag s
  hscr : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc

/-- The premises of `handleYield_rr`. -/
def SysYieldPre (aag : PASA L) (l : L) (s t : State DetExt) : Prop :=
  CurPre aag s ∧
  (∀ hd, (hd, s) ∈ ((getRefillHead s.curSc : SMonad DetExt Refill) s).1 → ∀ u ∈ ((chargeMid hd.rAmount : SMonad DetExt Unit) s).1, PostponePre aag l u.2) ∧
  (∀ hd, (hd, s) ∈ ((getRefillHead s.curSc : SMonad DetExt Refill) s).1 → ∀ u ∈ ((chargeMid hd.rAmount : SMonad DetExt Unit) t).1, PostponePre aag l u.2)

theorem yield_rr (aag : PASA L) (l : L) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (h : SysYieldPre aag l s t) :
    ERun aag l (withoutPreemption (handleYield : SMonad DetExt Unit) : NonDetE (State DetExt) Unit Unit) s t :=
  ERun.liftE fun x hx y hy => ⟨rfl, handleYield_rr aag l hI hA h.1.hp h.1.hct h.1.hSc h.1.hxt h.1.hctsc h.1.hsw h.1.hscr h.2.1 h.2.2 hx hy⟩

/-- `handleEvent (.syscallEvent call)` after the time update and the budget check. -/
def sysBody : Syscall → PMonad DetExt Unit
  | .sysSend => handleSend true
  | .sysNBSend => handleSend false
  | .sysCall => handleCall
  | .sysRecv => withoutPreemption <| handleRecv true true
  | .sysYield => withoutPreemption handleYield
  | .sysReplyRecv => do
    let replyCptr ← withoutPreemption <| getCapReg replyRegister
    handleInvocation false false true true replyCptr
    withoutPreemption <| handleRecv true true
  | .sysNBSendRecv => do
    let dest ← withoutPreemption <| getCapReg nbsendRecvDest
    handleInvocation false false true true dest
    withoutPreemption <| handleRecv true true
  | .sysNBSendWait => do
    let replyCptr ← withoutPreemption <| getCapReg replyRegister
    handleInvocation false false true true replyCptr
    withoutPreemption <| handleRecv true false
  | .sysWait => withoutPreemption <| handleRecv true false
  | .sysNBWait => withoutPreemption <| handleRecv false false
  | .sysNBRecv => withoutPreemption <| handleRecv false true

theorem handleEvent_sys (call : Syscall) : (handleEvent (.syscallEvent call) : PMonad DetExt Unit) =
    (do
      NonDetE.liftE updateTimeStamp
      let restart ← NonDetE.liftE checkBudgetRestart
      NonDetE.whenE restart (sysBody call)) := by
  cases call <;> rfl

/-- The precondition of each call's body, on the pair after the time update and the budget check. -/
def SysPre (aag : PASA L) (l : L) (K : State DetExt → Prop) (W : Invocation → State DetExt → Prop) : Syscall → State DetExt → State DetExt → Prop
  | .sysSend, s, t => InvPre aag l K W false true false false cap_register s t
  | .sysNBSend, s, t => InvPre aag l K W false false false false cap_register s t
  | .sysCall, s, t => InvPre aag l K W true true true false cap_register s t
  | .sysRecv, s, t => RecvTop aag true true s ∧ RecvTop aag true true t
  | .sysYield, s, t => SysYieldPre aag l s t
  | .sysReplyRecv, s, t => InvRecvPre aag l K W true true replyRegister s t
  | .sysNBSendRecv, s, t => InvRecvPre aag l K W true true nbsendRecvDest s t
  | .sysNBSendWait, s, t => InvRecvPre aag l K W true false replyRegister s t
  | .sysWait, s, t => RecvTop aag true false s ∧ RecvTop aag true false t
  | .sysNBWait, s, t => RecvTop aag false false s ∧ RecvTop aag false false t
  | .sysNBRecv, _, _ => False

theorem handleSend_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) {W : Invocation → State DetExt → Prop}
    (hW : HwAll aag l W) (bl : Bool) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hP : InvPre aag l K W false bl false false cap_register s t) : ERun aag l (handleSend bl) s t := by
  unfold handleSend
  exact inv_rr aag l ctx c hW false bl false false cap_register hI hA hP

theorem handleCall_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) {W : Invocation → State DetExt → Prop}
    (hW : HwAll aag l W) {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
    (hP : InvPre aag l K W true true true false cap_register s t) : ERun aag l handleCall s t := by
  unfold handleCall
  exact inv_rr aag l ctx c hW true true true false cap_register hI hA hP

theorem invRecv_rr (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) {W : Invocation → State DetExt → Prop}
    (hW : HwAll aag l W) (b cr : Bool) (hnb : cr = true → b = true) (reg : Register)
    (hF : ∀ th e, ReadsRespects aag l (fun σ : State DetExt => TopInv aag σ ∧ σ.curThread = th) (handleFault th e)) {s t : State DetExt}
    (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t) (hP : InvRecvPre aag l K W b cr reg s t) :
    ERun aag l (do
      let cptr ← withoutPreemption <| getCapReg reg
      handleInvocation false false true true cptr
      withoutPreemption <| handleRecv b cr : PMonad DetExt Unit) s t := by
  unfold withoutPreemption
  exact inv_recv_rr aag l ctx c hW b cr hnb reg hF hI hA hP


section Arms
variable (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) {W : Invocation → State DetExt → Prop}
  (hW : HwAll aag l W) (hF : ∀ th e, ReadsRespects aag l (fun σ : State DetExt => TopInv aag σ ∧ σ.curThread = th) (handleFault th e))
  {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
include ctx c hW hF hI hA

theorem arm_send (hP : SysPre aag l K W .sysSend s t) : ERun aag l (sysBody .sysSend) s t :=
  handleSend_rr aag l ctx c hW true hI hA hP

theorem arm_nbsend (hP : SysPre aag l K W .sysNBSend s t) : ERun aag l (sysBody .sysNBSend) s t :=
  handleSend_rr aag l ctx c hW false hI hA hP

theorem arm_call (hP : SysPre aag l K W .sysCall s t) : ERun aag l (sysBody .sysCall) s t :=
  handleCall_rr aag l ctx c hW hI hA hP

theorem arm_recv (hP : SysPre aag l K W .sysRecv s t) : ERun aag l (sysBody .sysRecv) s t :=
  recv_rr aag l true true (fun _ => rfl) hF hI hA hP.1 hP.2

theorem arm_wait (hP : SysPre aag l K W .sysWait s t) : ERun aag l (sysBody .sysWait) s t :=
  recv_rr aag l true false (fun h => nomatch h) hF hI hA hP.1 hP.2

theorem arm_nbwait (hP : SysPre aag l K W .sysNBWait s t) : ERun aag l (sysBody .sysNBWait) s t :=
  recv_rr aag l false false (fun h => nomatch h) hF hI hA hP.1 hP.2

theorem arm_yield (hP : SysPre aag l K W .sysYield s t) : ERun aag l (sysBody .sysYield) s t :=
  yield_rr aag l hI hA hP

theorem arm_replyrecv (hP : SysPre aag l K W .sysReplyRecv s t) : ERun aag l (sysBody .sysReplyRecv) s t :=
  invRecv_rr aag l ctx c hW true true (fun _ => rfl) replyRegister hF hI hA hP

theorem arm_nbsendrecv (hP : SysPre aag l K W .sysNBSendRecv s t) : ERun aag l (sysBody .sysNBSendRecv) s t :=
  invRecv_rr aag l ctx c hW true true (fun _ => rfl) nbsendRecvDest hF hI hA hP

theorem arm_nbsendwait (hP : SysPre aag l K W .sysNBSendWait s t) : ERun aag l (sysBody .sysNBSendWait) s t :=
  invRecv_rr aag l ctx c hW true false (fun h => nomatch h) replyRegister hF hI hA hP

/-- **Every call's body respects the equivalence** (`NBRecv` is D1's declared limit: no reply receive without blocking). -/
theorem sysBody_rr (call : Syscall) (hP : SysPre aag l K W call s t) : ERun aag l (sysBody call) s t := by
  cases call
  · exact arm_call aag l ctx c hW hF hI hA hP
  · exact arm_replyrecv aag l ctx c hW hF hI hA hP
  · exact arm_nbsendrecv aag l ctx c hW hF hI hA hP
  · exact arm_nbsendwait aag l ctx c hW hF hI hA hP
  · exact arm_send aag l ctx c hW hF hI hA hP
  · exact arm_nbsend aag l ctx c hW hF hI hA hP
  · exact arm_recv aag l ctx c hW hF hI hA hP
  · exact arm_yield aag l ctx c hW hF hI hA hP
  · exact hP.elim
  · exact arm_wait aag l ctx c hW hF hI hA hP
  · exact arm_nbwait aag l ctx c hW hF hI hA hP

end Arms

/-- The premises of `checkBudgetRestart_rr` on the post-update state (single-state). -/
structure CbrPre (aag : PASA L) (l : L) (s : State DetExt) : Prop where
  cur : CurPre aag s
  pre : ∀ u ∈ ((chargeMid s.consumedTime : SMonad DetExt Unit) s).1, NoTimeoutPre true u.2 ∧ PostponePre aag l u.2
  post : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) s).1, aag.canRead r.2.curThread ∧
    ∀ xt, r.2.kheap r.2.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc

section Event
variable (aag : PASA L) (l : L) {K : State DetExt → Prop} (ctx : RdCtx aag l K) (c : FfCtx aag K) {W : Invocation → State DetExt → Prop}
  (hW : HwAll aag l W) (hF : ∀ th e, ReadsRespects aag l (fun σ : State DetExt => TopInv aag σ ∧ σ.curThread = th) (handleFault th e))
  {s t : State DetExt} (hI : ReadsEquiv aag s t) (hA : AffectsEquiv aag l s t)
include ctx c hW hF hI hA

/-- **The `.syscallEvent` arm of `handleEvent` respects the equivalence** (every call but `NBRecv`): the time update, the budget check (`CbrPre` at the updated state `tsF s`), then the call's body
under `SysPre` at the states after the check (single-state, per run, over the check's deterministic outcome). -/
theorem syscallEvent_rr (call : Syscall) (hC : CbrPre aag l (tsF s))
    (hCT : ∀ u ∈ ((chargeMid (tsF s).consumedTime : SMonad DetExt Unit) (tsF t)).1, PostponePre aag l u.2)
    (hB : ∀ r ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF s)).1, ∀ r' ∈ ((checkBudgetRestart : SMonad DetExt Bool) (tsF t)).1,
      r.1 = true → SysPre aag l K W call r.2 r'.2) :
    ERun aag l (handleEvent (.syscallEvent call) : PMonad DetExt Unit) s t := by
  rw [handleEvent_sys]
  refine err_bind aag l (ERun.liftE fun x hx y hy => ⟨rfl, updateTimeStamp_rr aag l hI hA hx hy⟩) (fun a s1 t1 h1 g1 hI1 hA1 => ?_)
  obtain ⟨a1, s1', h1', e1⟩ := liftE_mem h1
  obtain ⟨b1, t1', g1', e2⟩ := liftE_mem g1
  have hs1 : s1 = tsF s := (Prod.mk.inj e1).2.trans (Prod.mk.inj (uts_mem h1')).2
  have ht1 : t1 = tsF t := (Prod.mk.inj e2).2.trans (Prod.mk.inj (uts_mem g1')).2
  subst hs1 ht1
  refine err_bind aag l (ERun.liftE fun x hx y hy => checkBudgetRestart_rr aag l hI1 hA1 hC.cur.hp hC.cur.hct hC.cur.hSc hC.cur.hxt hC.cur.hctsc hC.cur.hsw
    hC.cur.hscr hC.pre hCT hC.post hx hy) (fun restart s2 t2 h2 g2 hI2 hA2 => ?_)
  obtain ⟨r1, s2', h2', e3⟩ := liftE_mem h2
  obtain ⟨r2, t2', g2', e4⟩ := liftE_mem g2
  have hr1 : restart = r1 := Except.ok.inj (Prod.mk.inj e3).1
  have hs2 : s2 = s2' := (Prod.mk.inj e3).2
  have ht2 : t2 = t2' := (Prod.mk.inj e4).2
  by_cases hr : restart = true
  · subst hr hs2 ht2
    unfold NonDetE.whenE
    rw [if_pos rfl]
    exact sysBody_rr aag l ctx c hW hF hI2 hA2 call (hB _ h2' _ g2' hr1.symm)
  · unfold NonDetE.whenE
    rw [if_neg hr]
    exact ERun.pure () hI2 hA2

end Event

end

end Fl4ProofsA64.P4
