/-
P4 (DESIGN.md §9), x86_64 confidentiality **X-C3 Wave 2: the new arms of `performInvocation`**: IRQ handler set / clear, the domain
invocations (`DomainSet` included), replies and signals that move a scheduling context, and the TCB suspend / resume / scheduling /
copy-registers / unbind-notification / register arms with resume or suspend; and the receive that completes a bound active notification
with a scheduling context.
`Arm3X` lists, per invocation, the premises of the theorem it is wired to; they are [S] except in `cnodeAll` / `tcbAll` (every CNode and
TCB invocation, `invokeCnode_rr_all` / `invokeTcb_rr_all`), which also carry that theorem's `RdCtxX`: **[W]** (`recDel`, the finaliser and
the preemption point keep `PasRefined` and `K`, for every state) and **[P]** (finality agreement, readable current context). Excluded there:
`copyRegisters` with `resumeTarget`, `writeRegisters` with resume on the current thread. [P] `X86HwP`. No [J].
-/
import Fl4Proofs.P4.ConfHandleInvArmX1
import Fl4Proofs.P4.ConfInvIrqHandlerX
import Fl4Proofs.P4.ConfInvDomSetX
import Fl4Proofs.P4.ConfReplyScX2
import Fl4Proofs.P4.ConfNtfnScX2
import Fl4Proofs.P4.ConfNtfnScBoundX
import Fl4Proofs.P4.ConfInvTcbSuspResX
import Fl4Proofs.P4.ConfInvTcbSchedX2
import Fl4Proofs.P4.ConfInvTcbCopyX
import Fl4Proofs.P4.ConfInvCnodeAllX
import Fl4Proofs.P4.ConfTcbAllX

namespace Fl4Proofs.P4

open Fl4AcBase Fl4Spec Fl4Proofs.P3.Notif Fl4Proofs.P3.Endp
open Classical

noncomputable section

variable {L : Type} [HasIoAbs L]

inductive Arm3X (aag : PASX L) (l : L) [X86HwP] (block call donate : Bool) (s t : State DetExt) : Invocation → Prop
  | irqHandler (i : IrqHandlerInvocation) : XihOk aag s t i → Arm3X aag l block call donate s t (.invokeIRQHandler i)
  | domain (i : DomainInvocation) : XdomOk aag s i → Arm3X aag l block call donate s t (.invokeDomain i)
  | replyScPlain (r d : ObjRef) (g : Bool) : aag.canRead s.curThread → aag.canRead d → XrscPlain aag l s.curThread r d g s →
      XrscPlain aag l s.curThread r d g t → Arm3X aag l block call donate s t (.invokeReply r g)
  | replyScFault (r d : ObjRef) (f : Fault) (g : Bool) : aag.canRead s.curThread → aag.canRead d → XrscFault aag l s.curThread r d f s →
      XrscFault aag l s.curThread r d f t → Arm3X aag l block call donate s t (.invokeReply r g)
  | signalWake (n d : ObjRef) (rest : List ObjRef) (b : Badge) : aag.canRead n → aag.canRead d → XnscWake aag l n d rest b s →
      XnscWake aag l n d rest b t → Arm3X aag l block call donate s t (.invokeNotification n b)
  | signalBound (n d : ObjRef) (b : Badge) : aag.canRead n → aag.canRead d → XnscBound aag l n d b s → XnscBound aag l n d b t →
      Arm3X aag l block call donate s t (.invokeNotification n b)
  | suspend (tid : ObjRef) : aag.canRead tid → CxPre aag tid s → CxPre aag tid t → SuspPreX tid s → SuspPreX tid t →
      Arm3X aag l block call donate s t (.invokeTCB (.suspend tid))
  | resume (tid : ObjRef) : aag.canRead tid → RestPreX aag tid s → RestPreX aag tid t →
      Arm3X aag l block call donate s t (.invokeTCB (.resume tid))
  | unbindNtfn (tid : ObjRef) : aag.canRead tid → Arm3X aag l block call donate s t (.invokeTCB (.notificationControl tid none))
  | sched (tid : ObjRef) (x : Tcb) (slot : CslotPtr) (mcp prio : Option (Word8 × ObjRef)) (sc : Option (Option ObjRef)) :
      aag.canRead tid → s.kheap tid = some (.tcb x) → aag.objAbs tid ∈ aag.domainAbs x.tcbDomain →
      (prio ≠ none → runnable x.tcbState ∧ RschPre aag s) → (prio ≠ none → sc ≠ none → ∀ p, s.schedulerAction ≠ .switchThread p) →
      ScArmPreX aag tid sc s → ScArmPreX aag tid sc t →
      Arm3X aag l block call donate s t (.invokeTCB (.threadControlSched tid slot none mcp prio sc))
  | copyRegs (dest src : ObjRef) (suspendSource frame integer : Bool) (a : ArchCopyRegisterSets) : aag.canRead dest → aag.canRead src →
      RschPre aag s → (suspendSource = true → CxPre aag src s ∧ CxPre aag src t ∧ SuspPreX src s ∧ SuspPreX src t) →
      Arm3X aag l block call donate s t (.invokeTCB (.copyRegisters dest src suspendSource false frame integer a))
  | readSusp (src : ObjRef) (n : Word) (a : ArchCopyRegisterSets) : aag.canRead src → CxPre aag src s → CxPre aag src t →
      SuspPreX src s → SuspPreX src t → Arm3X aag l block call donate s t (.invokeTCB (.readRegisters src true n a))
  | writeResume (dest : ObjRef) (values : List Word) (a : ArchCopyRegisterSets) : aag.canRead dest → dest ≠ s.curThread →
      RestPreX aag dest s → RestPreX aag dest t → NoReplyX dest s → NoReplyX dest t →
      Arm3X aag l block call donate s t (.invokeTCB (.writeRegisters dest true values a))
  | cnodeAll (i : CnodeInvocation) (K : State DetExt → Prop) : RdCtxX aag K → XcdrPre aag l K s t i →
      Arm3X aag l block call donate s t (.invokeCNode i)
  | tcbAll (i : TcbInvocation) (K : State DetExt → Prop) : RdCtxX aag K → XtallPre aag l K s t i →
      Arm3X aag l block call donate s t (.invokeTCB i)

theorem perf_arm3_rrX [X86HwP] {aag : PASX L} {l : L} {block call donate : Bool} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) {oper : Invocation} (h : Arm3X aag l block call donate s t oper) :
    ERun aag l (performInvocation block call donate oper : PMonad DetExt (List Data)) s t := by
  cases h with
  | irqHandler i hi => exact xih_perform_rr hI hA block call donate i hi
  | domain i hi => exact xdom_perform_rr hI hA block call donate i hi
  | replyScPlain r d g hc hd ps pt =>
    refine liftE_rr (curRet_rrX hI (fun x hx y hy => ?_))
    exact (xrsc_reply_plain_rr aag l _ r d g hc hd s t hI hA ps pt x hx y hy).2
  | replyScFault r d f g hc hd ps pt =>
    refine liftE_rr (curRet_rrX hI (fun x hx y hy => ?_))
    exact (xrsc_reply_fault_rr aag l _ r d f g hc hd s t hI hA ps pt x hx y hy).2
  | signalWake n d rest b hn hd ps pt =>
    exact perfLift_rr fun x hx y hy => xnsc_sendSignal_wake_rr aag l n d rest b hn hd s t hI hA ps pt x hx y hy
  | signalBound n d b hn hd ps pt =>
    exact perfLift_rr fun x hx y hy => xnsc_sendSignal_bound_rr aag l n d b hn hd s t hI hA ps pt x hx y hy
  | suspend tid ht c c' y y' => exact invokeTcb_suspend_rr hI hA ht c c' y y'
  | resume tid ht r r' => exact invokeTcb_resume_rr hI hA ht r r'
  | unbindNtfn tid ht => exact invokeTcb_unbindNtfn_rr hI hA ht
  | sched tid x slot mcp prio sc ht hk hm hpr hq hsc hsc' => exact invokeTcb_sched_rr hI hA ht hk hm slot mcp prio sc hpr hq hsc hsc'
  | copyRegs dest src su frame integer a hd hs hr hsu => exact copyRegisters_rr hI hA hd hs su frame integer a hr hsu
  | readSusp src n a hs c c' y y' => exact readRegisters_susp_rr hI hA hs n a c c' y y'
  | writeResume dest values a hd hne r r' n n' => exact writeRegisters_resume_rr hI hA hd values a hne r r' n n'
  | cnodeAll i K ctx hp => exact perfSeq_rr fun x hx y hy => invokeCnode_rr_all ctx hI hA i hp hx hy
  | tcbAll i K ctx hp => exact invokeTcb_rr_all ctx hI hA i hp

/-! ### The receive that completes a bound active notification -/

/-- [S] A thread bound to the active notification `n`, receiving on the endpoint `e` without a Reply cap, whose signal may donate a context. -/
def Xtop2Complete (aag : PASX L) (p e n : ObjRef) (σ : State DetExt) : Prop :=
  (∃ x, σ.kheap p = some (.tcb x) ∧ x.tcbBoundNotification = some n) ∧ (∃ q, σ.kheap e = some (.endpoint q)) ∧
    ∀ l : L, XnscComplete aag l p n σ

theorem xtop2_recvComplete_eq {aag : PASX L} {l : L} {p e n : ObjRef} {σ : State DetExt} (h : Xtop2Complete aag p e n σ) (badge : Badge)
    (R : CapRights) (block : Bool) :
    (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) σ
      = (completeSignal n p : SMonad DetExt Unit) σ := by
  obtain ⟨⟨x, hx, hb⟩, ⟨q, hq⟩, c⟩ := h
  obtain ⟨nt, b, hn, hact⟩ := (c l).ntfn
  have bn : getTcbObjRef (Z := DetExt) Tcb.tcbBoundNotification p σ = ({(some n, σ)}, False) := by
    rw [← hb]; exact threadGet_eq _ hx
  unfold receiveIpc
  simp only [nd_pure_bind']
  rw [nd_bind_one (getEndpoint_eq hq), nd_bind_one bn]
  simp only [nd_pure_bind']
  rw [nd_bind_one (getNotification_eq hn)]
  rw [if_pos ⟨by simp, by simp [isActive, hact]⟩]
  rfl

theorem xtop2_recvComplete_rr {aag : PASX L} {l : L} {p e n : ObjRef} {s t : State DetExt} (hI : ReadsEquivX aag s t)
    (hA : AffectsEquivX aag l s t) (hp : aag.canRead p) (hn : aag.canRead n) (ps : Xtop2Complete aag p e n s)
    (pt : Xtop2Complete aag p e n t) (badge : Badge) (R : CapRights) (block : Bool) :
    ERun aag l (receiveIpc (Z := DetExt) p (.endpointCap e badge R) block .nullCap : SMonad DetExt Unit) s t := fun x hx y hy => by
  rw [xtop2_recvComplete_eq (l := l) ps] at hx
  rw [xtop2_recvComplete_eq (l := l) pt] at hy
  exact ⟨rfl, (xnsc_completeSignal_rr aag l p n hp hn s t hI hA (ps.2.2 l) (pt.2.2 l) x hx y hy).2⟩

end

end Fl4Proofs.P4
