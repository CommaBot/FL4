/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3: the arms of `performInvocation`, part 1** (A64 `ConfInvTopFull`): Endpoint, Notification,
Reply, IRQ control, IRQ handler (acknowledge only), the domain schedule, SchedContext and SchedControl.
`Arm1X` lists, per invocation, the [S] premises of the X-C2 theorem it is wired to; an invocation (or case) with no constructor is not
covered: `setIRQHandler` / `clearIRQHandler` (they delete a cap), `invokeDomainSet`, replies to a caller with a scheduling context.
[P] `X86HwP` (IRQ control). No [J]/[W], no `∀ σ` hook.
-/
import Fl4Proofs.P4.ConfSyscallFrontX
import Fl4Proofs.P4.ConfIpcSendTopX
import Fl4Proofs.P4.ConfIpcSendDonTopX
import Fl4Proofs.P4.ConfSignalX
import Fl4Proofs.P4.ConfIpcReplyX2
import Fl4Proofs.P4.ConfIrqX
import Fl4Proofs.P4.ConfDomSchedX
import Fl4Proofs.P4.ConfInvScUnbindX
import Fl4Proofs.P4.ConfInvScYieldX3
import Fl4Proofs.P4.ConfInvScCtlX2

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

/-- A step taken on the current thread, then `return []`. -/
theorem curRet_rrX {aag : PASX L} {l : L} {s t : State DetExt} (hI : ReadsEquivX aag s t) {f : ObjRef → SMonad DetExt Unit}
    (h : ∀ x ∈ (f s.curThread s).1, ∀ y ∈ (f s.curThread t).1, ReadsEquivX aag x.2 y.2 ∧ AffectsEquivX aag l x.2 y.2) :
    ERun aag l (do
      let th ← NonDet.gets fun σ : State DetExt => σ.curThread
      f th
      return ([] : List Data) : SMonad DetExt (List Data)) s t := fun x hx y hy => by
  have run : ∀ (σ : State DetExt) (z : List Data × State DetExt), z ∈ ((do
      let th ← NonDet.gets fun σ : State DetExt => σ.curThread
      f th
      return ([] : List Data) : SMonad DetExt (List Data)) σ).1 → z.1 = [] ∧ ∃ w ∈ (f σ.curThread σ).1, z.2 = w.2 := fun σ z hz => by
    rw [nd_bind_one (show (NonDet.gets fun σ : State DetExt => σ.curThread : SMonad DetExt ObjRef) σ = ({(σ.curThread, σ)}, False) from rfl)] at hz
    obtain ⟨w, hw, hz⟩ := bind_mem hz
    have e := pure_mem hz
    exact ⟨by rw [e], w, hw, by rw [e]⟩
  obtain ⟨a1, w1, m1, e1⟩ := run s x hx
  obtain ⟨a2, w2, m2, e2⟩ := run t y hy
  rw [← hI.curThread] at m2
  rw [e1, e2]
  exact ⟨a1.trans a2.symm, h w1 m1 w2 m2⟩

/-- The covered invocations of this file with their premises, on the pair of states in which the invocation is performed. -/
inductive Arm1X (aag : PASX L) (l : L) (block call donate : Bool) (s t : State DetExt) : Invocation → Prop
  | send (ep : ObjRef) (badge : Badge) (cg cgr : Bool) : donate = false → aag.canRead s.curThread → aag.canRead ep →
      XstSendPre aag s.curThread ep block call cg cgr s → XstSendPre aag s.curThread ep block call cg cgr t →
      Arm1X aag l block call donate s t (.invokeEndpoint ep badge cg cgr)
  | sendDonate (ep : ObjRef) (badge : Badge) (cg cgr : Bool) : donate = true → aag.canRead s.curThread → aag.canRead ep →
      XdtSendPre aag s.curThread ep block call cg cgr s → XdtSendPre aag s.curThread ep block call cg cgr t →
      Arm1X aag l block call donate s t (.invokeEndpoint ep badge cg cgr)
  | signal (n : ObjRef) (b : Badge) : SigPending n s → SigPending n t → Arm1X aag l block call donate s t (.invokeNotification n b)
  | replyNone (r : ObjRef) (g : Bool) : XryNone r s → XryNone r t → Arm1X aag l block call donate s t (.invokeReply r g)
  | replyPlain (r d : ObjRef) (g : Bool) : aag.canRead s.curThread → XryHead s.curThread r d g s → XryHead s.curThread r d g t →
      Arm1X aag l block call donate s t (.invokeReply r g)
  | replyFault (r d : ObjRef) (f : Fault) (g : Bool) : aag.canRead s.curThread → XrfHead s.curThread r d f s →
      XrfHead s.curThread r d f t → Arm1X aag l block call donate s t (.invokeReply r g)
  | irqControl (i : IrqControlInvocation) : CdtLab aag s → CdtLab aag t → aag.canRead (irqCtlSrc i).1 → aag.canRead (irqCtlDest i).1 →
      aag.objAbs (irqCtlSrc i).1 = aag.objAbs (irqCtlDest i).1 → Arm1X aag l block call donate s t (.invokeIRQControl i)
  | irqAck (irq : Irq) : Arm1X aag l block call donate s t (.invokeIRQHandler (.aCKIrq irq))
  | domConfigure (index : Nat) (domain : Domain) (duration : DomainDuration) :
      Arm1X aag l block call donate s t (.invokeDomain (.invokeDomainScheduleConfigure index domain duration))
  | domSetStart (index : Nat) : SwOkX aag s →
      (∀ p x sc, s.schedulerAction = .switchThread p → s.kheap p = some (.tcb x) → x.tcbSchedContext = some sc → aag.canRead sc) →
      Arm1X aag l block call donate s t (.invokeDomain (.invokeDomainScheduleSetStart index))
  | scNtfn (iv : SchedContextInvocation) : ScNtfnPreX aag iv s → ScNtfnPreX aag iv t →
      Arm1X aag l block call donate s t (.invokeSchedContext iv)
  | scUnbind (sc : ObjRef) : aag.canRead sc → UnbPreX aag sc s → UnbPreX aag sc t →
      Arm1X aag l block call donate s t (.invokeSchedContext (.invokeSchedContextUnbind sc))
  | scYield (sc : ObjRef) : aag.canRead sc → YtAllX aag sc s → YtAllX aag sc t →
      Arm1X aag l block call donate s t (.invokeSchedContext (.invokeSchedContextYieldTo sc))
  | scControl (p : ObjRef) (b per : Ticks) (mr : Nat) (badge : Badge) (flag : Data) : aag.canRead p → CfgPreX aag p s →
      (∀ sc n, s.kheap p = some (.schedContext sc n) →
        ∀ z ∈ ((do cfgPreX p sc; cfgRefillX p sc b per mr : SMonad DetExt Unit) s).1, TailPreX aag l p sc z.2) →
      (∀ sc n, t.kheap p = some (.schedContext sc n) →
        ∀ z ∈ ((do cfgPreX p sc; cfgRefillX p sc b per mr : SMonad DetExt Unit) t).1, TailPreX aag l p sc z.2) →
      Arm1X aag l block call donate s t (.invokeSchedControl (.invokeSchedControlConfigureFlags p b per mr badge flag))

theorem perf_arm1_rrX [X86HwP] {aag : PASX L} {l : L} {block call donate : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {oper : Invocation} (h : Arm1X aag l block call donate s t oper) :
    ERun aag l (performInvocation block call donate oper : PMonad DetExt (List Data)) s t := by
  cases h with
  | send ep badge cg cgr hd hc he ps pt =>
    subst hd
    refine liftE_rr (curRet_rrX hI (fun x hx y hy => ?_))
    exact (xst_sendIpc_rr aag l block call badge cg cgr _ ep hc he s t hI hA ps pt x hx y hy).2
  | sendDonate ep badge cg cgr hd hc he ps pt =>
    subst hd
    refine liftE_rr (curRet_rrX hI (fun x hx y hy => ?_))
    exact (xdt_sendIpc_rr aag l block call badge cg cgr _ ep hc he s t hI hA ps pt x hx y hy).2
  | signal n b ps pt =>
    exact perfLift_rr fun x hx y hy => sendSignal_rr aag l n b s t hI hA ps pt x hx y hy
  | replyNone r g ps pt =>
    refine liftE_rr (curRet_rrX hI (fun x hx y hy => ?_))
    exact (xry_reply_none_rr aag l _ r g s t hI hA ps pt x hx y hy).2
  | replyPlain r d g hc ps pt =>
    refine liftE_rr (curRet_rrX hI (fun x hx y hy => ?_))
    exact (xry_reply_plain_rr aag l _ r d g hc s t hI hA ps pt x hx y hy).2
  | replyFault r d f g hc ps pt =>
    refine liftE_rr (curRet_rrX hI (fun x hx y hy => ?_))
    exact (xrf_reply_fault_rr aag l _ r d f g hc s t hI hA ps pt x hx y hy).2
  | irqControl i cs ct h1 h2 h3 => exact perfSeq_rr (invokeIrqControl_rr hI hA cs ct i h1 h2 h3)
  | irqAck irq => exact perfLift_rr (ackIrq_rr hI hA irq)
  | domConfigure index domain duration =>
    exact perfLiftRet_rr fun x hx y hy => domainScheduleConfigure_rr hI hA index domain duration hx hy
  | domSetStart index h1 h2 => exact perfLiftRet_rr fun x hx y hy => domainSetStart_rr hI hA h1 h2 index hx hy
  | scNtfn iv ps pt => exact liftE_rr fun x hx y hy => invokeSchedContext_ntfn_rrX aag l hI hA iv ps pt hx hy
  | scUnbind sc hc ps pt => exact liftE_rr fun x hx y hy => invokeSchedContextUnbind_rrX aag l hI hA hc ps pt hx hy
  | scYield sc hc ps pt => exact liftE_rr fun x hx y hy => invokeSchedContextYieldTo_full_rrX aag l hI hA hc ps pt hx hy
  | scControl p b per mr badge flag hc ps hs ht =>
    exact perfLift_rr fun x hx y hy => ⟨rfl, invokeSchedControl_rrX aag l hI hA hc ps b per mr badge flag hs ht hx hy⟩

end

end Fl4Proofs.P4
