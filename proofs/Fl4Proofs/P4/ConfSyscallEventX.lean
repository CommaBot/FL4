/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the `syscallEvent` arm of `handleEvent`** (A64 `ConfTopSys`): `updateTimeStamp`,
`checkBudgetRestart`, and the eleven calls (`handleSend` / `handleCall` / `handleRecv` / `handleYield` and the three send-then-receive).
Premises, all [S], on the entry pair or on outcomes of earlier stages: `CbrOkX` for the budget check, `CallPreX` for the call.
[P] `X86HwP`. No [J]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfSyscallRecvX
import Fl4Proofs.P4.ConfTopIrqX
import Fl4Proofs.P4.ConfTopBudgetX3

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- [S] What `chargeBudget` needs of the entry pair. -/
structure ChargePreX (aag : PASX L) (l : L) (c : Ticks) (canTimeout : Bool) (s t : State DetExt) : Prop where
  sc : aag.canRead s.curSc
  cur : aag.canRead s.curThread
  hasSc : ∃ sc n, s.kheap s.curSc = some (.schedContext sc n)
  hasT : ∃ xt, s.kheap s.curThread = some (.tcb xt)
  tsc : ∀ xt, s.kheap s.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc
  sw : SwOkX aag s
  swSc : ∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc
  mid : ∀ u ∈ ((chargeMid c : SMonad DetExt Unit) s).1, NoTimeoutPre canTimeout u.2 ∧ PostponePre aag l u.2
  midT : ∀ u ∈ ((chargeMid c : SMonad DetExt Unit) t).1, PostponePre aag l u.2

/-- [S] What `checkBudgetRestart` needs. -/
structure CbrPreX (aag : PASX L) (l : L) (s t : State DetExt) : Prop extends ChargePreX aag l s.consumedTime true s t where
  post : ∀ r ∈ ((checkBudget : SMonad DetExt Bool) s).1, aag.canRead r.2.curThread ∧
    ∀ xt, r.2.kheap r.2.curThread = some (.tcb xt) → ∀ sc, xt.tcbSchedContext = some sc → aag.canRead sc

/-- [S] What `handleYield` needs: the head refill amount is charged. -/
def YieldPreX (aag : PASX L) (l : L) (s t : State DetExt) : Prop :=
  ∃ c n, s.kheap s.curSc = some (.schedContext c n) ∧ c.scRefills ≠ [] ∧ ChargePreX aag l (refillHd c).rAmount false s t

/-- [S] The budget check: the full charge premises, or enough budget in a live domain. -/
def CbrOkX (aag : PASX L) (l : L) (s t : State DetExt) : Prop :=
  CbrPreX aag l s t ∨ (BudgetOkX aag s ∧ isCurDomainExpired s = false)

theorem cbr_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (h : CbrOkX aag l s t) : ERun aag l (checkBudgetRestart : SMonad DetExt Bool) s t := fun x hx y hy => by
  rcases h with p | ⟨b, d⟩
  · exact checkBudgetRestart_rrX aag l hI hA p.sc p.cur p.hasSc p.hasT p.tsc p.sw p.swSc p.mid p.midT p.post hx hy
  · have d' : isCurDomainExpired t = false := by
      rw [← d]; unfold isCurDomainExpired; rw [hI.domainTime]
    rw [checkBudgetRestart_suffX b.2 d hx, checkBudgetRestart_suffX (BudgetOkX.transfer hI b).2 d' hy]
    exact ⟨rfl, hI, hA⟩

theorem handleYield_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (h : YieldPreX aag l s t) : ERun aag l (handleYield : SMonad DetExt Unit) s t := fun x hx y hy => by
  obtain ⟨c, n, hk, hne, p⟩ := h
  have ec : s.curSc = t.curSc := hI.curSc (Or.inl p.sc)
  have hk' : t.kheap s.curSc = some (.schedContext c n) := by rw [← kheap_obsX hI hA (Or.inl p.sc)]; exact hk
  have run : ∀ σ : State DetExt, σ.curSc = s.curSc → σ.kheap s.curSc = some (.schedContext c n) →
      (handleYield : SMonad DetExt Unit) σ = ((do
        chargeBudget (refillHd c).rAmount false
        setScObjRef scConsumedUpdate s.curSc (c.scConsumed + σ.consumedTime) : SMonad DetExt Unit)) σ := fun σ hs hσ => by
    have g : (NonDet.gets fun σ : State DetExt => σ.curSc : SMonad DetExt ObjRef) σ = ({(s.curSc, σ)}, False) := by rw [← hs]; rfl
    have hd : (getRefillHead s.curSc : SMonad DetExt Refill) σ = ({(refillHd c, σ)}, False) := by
      have r : readRefillHead (Z := DetExt) s.curSc σ = some (refillHd c) := by rw [readRefillHead_eq hσ, if_neg hne]
      simp [getRefillHead, NonDet.getsThe, r, NonDet.assertOpt]; rfl
    unfold handleYield
    rw [nd_bind_one g, nd_bind_one (xsc_getSc hσ),
      nd_bind_one (show (NonDet.gets fun σ : State DetExt => σ.consumedTime : SMonad DetExt Time) σ = ({(σ.consumedTime, σ)}, False) from rfl),
      nd_bind_one hd]
  rw [run s rfl hk] at hx
  rw [run t ec.symm hk', ← hI.consumedTime] at hy
  obtain ⟨a, ha, hx⟩ := bind_mem hx
  obtain ⟨b, hb, hy⟩ := bind_mem hy
  have q := chargeBudget_rrX aag l hI hA (refillHd c).rAmount false p.sc p.cur p.hasSc p.hasT p.tsc p.sw p.swSc p.mid p.midT ha hb
  exact ⟨rfl, cfgWr_rrX aag l q.1 q.2 p.sc _ hx hy⟩

/-- [S] A call that sends: the cap is read from register `reg`. -/
structure InvPreX (aag : PASX L) (l : L) [X86HwP] (calling blocking canDonate firstPhase : Bool) (reg : Register)
    (s t : State DetExt) : Prop where
  front : FrontPreX aag s.curThread s
  hi : ∀ cptr, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) s).1 → HiPreX aag l calling blocking canDonate firstPhase cptr s t

theorem inv_rrX [X86HwP] {aag : PASX L} {l : L} {calling blocking canDonate firstPhase : Bool} {reg : Register} {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (h : InvPreX aag l calling blocking canDonate firstPhase reg s t) :
    ERun aag l (do
      let cptr ← NonDetE.liftE <| getCapReg reg
      handleInvocation calling blocking canDonate firstPhase cptr : PMonad DetExt Unit) s t := by
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h.front
  have rs := getCapReg_eqX (σ := s) (x := x) hk reg
  have rt := getCapReg_eqX (σ := t) (x := x) (by rw [← hI.curThread]; exact hk') reg
  intro a ha b hb
  rw [hiOkEX (hiLiftX rs)] at ha
  rw [hiOkEX (hiLiftX rt)] at hb
  exact handleInvocation_rrX hI hA (h.hi _ (by rw [rs]; exact rfl)) a ha b hb

/-- [S] The receive after a send on `reg` finds its premises. -/
def RecvAfterX (aag : PASX L) (canReply : Bool) (reg : Register) (s t : State DetExt) : Prop :=
  ∀ cptr, (cptr, s) ∈ ((getCapReg reg : SMonad DetExt CapRef) s).1 → ∀ s1 t1,
    (Except.ok (), s1) ∈ ((handleInvocation false false true true cptr : PMonad DetExt Unit) s).1 →
    (Except.ok (), t1) ∈ ((handleInvocation false false true true cptr : PMonad DetExt Unit) t).1 → RecvPreX aag true canReply s1 t1

/-- A send on `reg`, then a receive. -/
theorem invRecv_rrX [X86HwP] {aag : PASX L} {l : L} {canReply : Bool} {reg : Register} {s t : State DetExt}
    (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t) (h : InvPreX aag l false false true true reg s t)
    (hr : RecvAfterX aag canReply reg s t) :
    ERun aag l (do
      let cptr ← NonDetE.liftE <| getCapReg reg
      handleInvocation false false true true cptr
      withoutPreemption <| handleRecv true canReply : PMonad DetExt Unit) s t := by
  obtain ⟨x, hk, hk', -⟩ := front_tcbX hI hA h.front
  have rs := getCapReg_eqX (σ := s) (x := x) hk reg
  have rt := getCapReg_eqX (σ := t) (x := x) (by rw [← hI.curThread]; exact hk') reg
  have hm : (dataToCptr (x.tcbArch.tcbContext.userRegs reg), s) ∈ ((getCapReg reg : SMonad DetExt CapRef) s).1 := by rw [rs]; exact rfl
  intro a ha b hb
  rw [hiOkEX (hiLiftX rs)] at ha
  rw [hiOkEX (hiLiftX rt)] at hb
  exact err_bind (handleInvocation_rrX hI hA (h.hi _ hm))
    (fun _ s1 t1 g1 g2 I1 A1 => liftE_rr (handleRecv_rrX I1 A1 (hr _ hm s1 t1 g1 g2))) a ha b hb

/-- [S] The premises of each call on the pair after the budget check. -/
def CallPreX (aag : PASX L) (l : L) [X86HwP] (s t : State DetExt) : Syscall → Prop
  | .sysSend => InvPreX aag l false true false false cap_register s t
  | .sysNBSend => InvPreX aag l false false false false cap_register s t
  | .sysCall => InvPreX aag l true true true false cap_register s t
  | .sysRecv => RecvPreX aag true true s t
  | .sysWait => RecvPreX aag true false s t
  | .sysNBWait => RecvPreX aag false false s t
  | .sysNBRecv => RecvPreX aag false true s t
  | .sysYield => YieldPreX aag l s t
  | .sysReplyRecv => InvPreX aag l false false true true replyRegister s t ∧ RecvAfterX aag true replyRegister s t
  | .sysNBSendRecv => InvPreX aag l false false true true nbsendRecvDest s t ∧ RecvAfterX aag true nbsendRecvDest s t
  | .sysNBSendWait => InvPreX aag l false false true true replyRegister s t ∧ RecvAfterX aag false replyRegister s t

/-- The dispatch of `handleEvent (.syscallEvent call)`. -/
def sysBodyX : Syscall → PMonad DetExt Unit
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

theorem handleEvent_sysX (call : Syscall) : (handleEvent (.syscallEvent call) : PMonad DetExt Unit) = (do
    NonDetE.liftE updateTimeStamp
    let restart ← NonDetE.liftE checkBudgetRestart
    NonDetE.whenE restart (sysBodyX call)) := by
  cases call <;> rfl

theorem sysBody_rrX [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (call : Syscall) (h : CallPreX aag l s t call) : ERun aag l (sysBodyX call) s t := by
  cases call with
  | sysSend => exact inv_rrX hI hA h
  | sysNBSend => exact inv_rrX hI hA h
  | sysCall => exact inv_rrX hI hA h
  | sysRecv => exact liftE_rr (handleRecv_rrX hI hA h)
  | sysWait => exact liftE_rr (handleRecv_rrX hI hA h)
  | sysNBWait => exact liftE_rr (handleRecv_rrX hI hA h)
  | sysNBRecv => exact liftE_rr (handleRecv_rrX hI hA h)
  | sysYield => exact liftE_rr (handleYield_rrX hI hA h)
  | sysReplyRecv => exact invRecv_rrX hI hA h.1 h.2
  | sysNBSendRecv => exact invRecv_rrX hI hA h.1 h.2
  | sysNBSendWait => exact invRecv_rrX hI hA h.1 h.2

/-- **The `syscallEvent` arm respects the equivalence.** -/
theorem syscallEvent_rrX [X86HwP] {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) (hA : AffectsEquivX aag l s t)
    (call : Syscall)
    (hb : ∀ s1 t1, ((), s1) ∈ ((updateTimeStamp : SMonad DetExt Unit) s).1 → ((), t1) ∈ ((updateTimeStamp : SMonad DetExt Unit) t).1 →
      CbrOkX aag l s1 t1 ∧ ∀ s2 t2, (true, s2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) s1).1 →
        (true, t2) ∈ ((checkBudgetRestart : SMonad DetExt Bool) t1).1 → CallPreX aag l s2 t2 call) :
    ERun aag l (handleEvent (.syscallEvent call) : PMonad DetExt Unit) s t := by
  rw [handleEvent_sysX]
  have lm : ∀ {α : Type} {m : SMonad DetExt α} {σ σ1 : State DetExt} {a : α},
      (Except.ok a, σ1) ∈ ((NonDetE.liftE m : PMonad DetExt α) σ).1 → (a, σ1) ∈ (m σ).1 := fun g => by
    obtain ⟨y, s', hy, e⟩ := liftE_mem g
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    rw [Except.ok.inj e1, e2]; exact hy
  have u : ERun aag l (updateTimeStamp : SMonad DetExt Unit) s t := fun x hx y hy => ⟨rfl, updateTimeStamp_rrX aag l hI hA hx hy⟩
  refine err_bind (liftE_rr u) (fun _ s1 t1 g1 g2 I1 A1 => ?_)
  obtain ⟨p, k⟩ := hb s1 t1 (lm g1) (lm g2)
  refine err_bind (liftE_rr (cbr_rrX I1 A1 p)) (fun r s2 t2 h1 h2 I2 A2 => ?_)
  unfold NonDetE.whenE
  cases r with
  | true => rw [if_pos rfl]; exact sysBody_rrX I2 A2 call (k s2 t2 (lm h1) (lm h2))
  | false =>
    rw [if_neg (by simp)]
    intro a ha b hb'
    have e1 : a = (Except.ok (), s2) := ha
    have e2 : b = (Except.ok (), t2) := hb'
    rw [e1, e2]; exact ⟨rfl, I2, A2⟩

end

end Fl4Proofs.P4
