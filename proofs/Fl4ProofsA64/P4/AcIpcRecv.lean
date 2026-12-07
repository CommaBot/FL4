/-
P4 (DESIGN.md §9), S3a, AArch64: **receiving from a waiting sender** (the `sendEP` arm of `receiveIpc`, from the dequeue
on), for a sender without grant: the receiver is the subject, the sender of any label ends one `tcbReceive` rule from its
entry TCB (running, inactive, or awaiting the reply, its context possibly donated to the receiver), and only the
receiver's buffer is written (l4v `receive_ipc_integrity_autarch`).

Hypotheses on the entry state: the receiver's authority and its Reply object's label, link facts of the sender's context
(`DonOk`), `ReplyLinkOk` (**G15**) on the `replyPush` path, and the receiver's buffer facts. No [J]/[P]/[W] premises.
-/
import Fl4ProofsA64.P4.AcIpcSignal
import Fl4ProofsA64.P4.AcFinSched

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec
open Classical

noncomputable section

variable {L Z : Type} [StateExt Z] {aag : PASA L}
variable {σ0 σ σ' : State Z} {p : ObjRef} {B : Set ObjRef}

/-- l4v's fault message builder (the receive side uses it): at most a consumed-time charge. -/
theorem makeFaultMsg_fc (f : Fault) (t : ObjRef) : FCOp (makeFaultMsg f t : SMonad Z (Data × List Data)) := by
  cases f with
  | timeout badge =>
    unfold makeFaultMsg
    refine FCOp.bind (FCOp.getsThe _) fun tcb => ?_
    cases tcb.tcbSchedContext with
    | none => exact FCOp.pure _
    | some sc =>
      refine FCOp.bind ?_ fun _ => FCOp.pure _
      unfold schedContextUpdateConsumed
      refine FCOp.bind (inferInstance : IsFC (getSchedContext (Z := Z) sc)).fc fun s => ?_
      refine FCOp.bind (FCOp.pure _) fun c => ?_
      refine FCOp.ite _ ?_ ?_ <;>
        exact FCOp.bind (FCOp.updateSchedContext _ _ (Fact.out)) fun _ => FCOp.pure _
  | capFault c rp lf => exact fl4MakeFaultMsg_fc (.capFault c rp lf) t
  | unknownSyscallException n => exact fl4MakeFaultMsg_fc (.unknownSyscallException n) t
  | userException e c => exact fl4MakeFaultMsg_fc (.userException e c) t
  | archFault af => exact fl4MakeFaultMsg_fc (.archFault af) t

theorem doFaultTransfer_xfer {σ : State Z} {badge : Data} {sender recv : ObjRef} {buf : Option ObjRef}
    {B : Set ObjRef} {x : Unit × State Z}
    (hbuf : ∀ b, buf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B)
    (h : x ∈ ((doFaultTransfer badge sender recv buf : SMonad Z Unit) σ).1) :
    ∃ σ1, FrameC σ σ1 ∧ XferA recv B σ1 x.2 := by
  unfold doFaultTransfer at h
  obtain ⟨y1, hy1, h1⟩ := bind_mem h
  have e1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault sender)).ro σ y1 hy1
  rw [e1] at h1
  have split : ∃ f, x ∈ ((do
        let r ← makeFaultMsg f sender
        match r with
        | (label, msg) => do
          let sent ← setMrs recv buf msg
          setMessageInfo recv ⟨sent, 0, 0, label⟩
          asUser recv <| setRegister badge_register badge : SMonad Z Unit) σ).1 := by
    cases hf : y1.1 with
    | none =>
      rw [hf] at h1
      dsimp only [letFun] at h1
      obtain ⟨y2, hy2, _⟩ := bind_mem h1
      simp [NonDet.fail] at hy2
    | some f =>
      rw [hf] at h1
      dsimp only [letFun] at h1
      obtain ⟨y2, hy2, h2⟩ := bind_mem h1
      rw [pure_mem hy2] at h2
      exact ⟨f, h2⟩
  obtain ⟨f, h2⟩ := split
  obtain ⟨y3, hy3, h3⟩ := bind_mem h2
  have F := makeFaultMsg_fc f sender σ y3 hy3
  obtain ⟨⟨label, msg⟩, s3⟩ := y3
  obtain ⟨y4, hy4, h4⟩ := bind_mem h3
  have X1 := setMrs_xfer hbuf hy4
  obtain ⟨y5, hy5, h5⟩ := bind_mem h4
  have X2 := setMessageInfo_xfer recv B hy5
  exact ⟨s3, F, (X1.trans X2).trans (asUser_setRegister_xfer recv B h5)⟩

/-- The transfer into the subject's own thread `q`, while `p` is deferred. -/
theorem SendK.xferOwn (hm : aag.mayEditReadyQueues) (k : SendK aag σ0 p B σ) {q : ObjRef} (hq : q ≠ p)
    (hown : aag.objAbs q = aag.subject) (x : XferA q B σ σ') : SendK aag σ0 p B σ' := by
  have hpq : p ≠ q := Ne.symm hq
  have keep : σ'.kheap p = σ.kheap p := by
    rcases x.heap with e | ⟨t, regs, _, e⟩
    · rw [e]
    · rw [e, Function.update_of_ne hpq]
  have hold1 : ∃ σ1 : State Z, HoldBut aag σ0 p σ1 ∧ σ1.kheap = σ'.kheap ∧ σ1.cdt = σ.cdt ∧
      σ1.isOriginalCap = σ.isOriginalCap ∧ σ1.interruptIrqNode = σ.interruptIrqNode ∧
      σ1.interruptStates = σ.interruptStates ∧ σ1.machineState = σ.machineState ∧ σ1.archState = σ.archState := by
    rcases x.heap with e | ⟨t, regs, ht, e⟩
    · exact ⟨σ, k.hold, e.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · refine ⟨updHeap σ q (.tcb { t with tcbArch := setRegs t.tcbArch regs }), ?_, e.symm, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine k.hold.other hm hq ht trivial trivial (fun _ => rfl) (k.hold.chain hq ht ?_)
      exact IntegrityAtomic.lrefl _ _ (by rw [hown]; rfl)
  obtain ⟨σ1, h1, ek, ec, eo, ei, es, em, ea⟩ := hold1
  refine { pas := x.pas k.pas, hold := ?_, mem := fun a ha => (x.mem a ha).trans (k.mem a ha), caps := ?_, tcbp := ?_ }
  · have f : FrameQ (restoreAt σ0 p σ1) (restoreAt σ0 p σ') := by
      refine ⟨?_, x.cdt.trans ec.symm, x.orig.trans eo.symm, x.irqNode.trans ei.symm, x.irqState.trans es.symm,
        ⟨rfl, ?_, ?_, ?_⟩, x.arch.trans ea.symm⟩
      · show Function.update σ'.kheap p (σ0.kheap p) = Function.update σ1.kheap p (σ0.kheap p)
        rw [ek]
      · show σ'.machineState.deviceState = σ1.machineState.deviceState
        rw [em]; exact x.mach.dev
      · show σ'.machineState.vcpuState = σ1.machineState.vcpuState
        rw [em]; exact x.mach.vcpu
      · show σ'.machineState.fpuState = σ1.machineState.fpuState
        rw [em]; exact x.mach.fpu
    exact Hold.frameQ h1 f hm
  · rcases x.heap with e | ⟨t, regs, h, e⟩
    · funext ptr
      refine Eq.trans ?_ (congrFun k.caps ptr)
      unfold capsOfState
      rw [e]
    · exact (capsOfState_update_same (σ' := σ') h e rfl).trans k.caps
  · rw [keep]; exact k.tcbp

/-- What `receiveIpc` does with a waiting sender, from the dequeue on (its text, verbatim). -/
def recvTail (thread sender epptr : ObjRef) (reply : Option ObjRef) : SMonad Z Unit := do
  tcbEpDequeue sender epptr
  let senderState ← getThreadState sender
  let data ← match senderState with
    | .blockedOnSend _ref data => pure data
    | _ => NonDet.fail
  doIpcTransfer sender (some epptr)
    data.senderBadge data.senderCanGrant
    thread
  let scPtr ← getTcbObjRef Tcb.tcbSchedContext sender
  ifSporadicCurScAssertRefillUnblockCheck scPtr
  let fault ← threadGet Tcb.tcbFault sender
  if data.senderIsCall ∨ fault ≠ none
  then
    if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ reply ≠ none
    then do
      let senderSc ← getTcbObjRef Tcb.tcbSchedContext sender
      let donate ← pure (decide (senderSc ≠ none ∧ ¬(fault.elim false isTimeoutFault = true)))
      Fl4SpecA64.replyPush sender thread (the reply) donate
    else setThreadState sender .inactive
  else do
    setThreadState sender .running
    possibleSwitchTo sender

/-- Hypotheses of a receive by `thread` from the blocked `sender` (entry TCB `ts`, payload `data`). -/
structure RecvHyp (aag : PASA L) (thread ep sender : ObjRef) (reply : Option ObjRef) (data : SenderPayload)
    (ts tr : Tcb) (σ : State Z) : Prop where
  own : aag.objAbs thread = aag.subject
  ne : thread ≠ sender
  recv : (aag.subject, .receive, aag.objAbs ep) ∈ aag.policy
  snd : σ.kheap sender = some (.tcb ts)
  st : ts.tcbState = .blockedOnSend ep data
  noGrant : data.senderCanGrant = false
  rcv : σ.kheap thread = some (.tcb tr)
  replyOwn : ∀ r, reply = some r → aag.objAbs r = aag.subject
  link : ∀ r, reply = some r → (data.senderIsCall ∨ ts.tcbFault ≠ none) → data.senderCanGrantReply = true →
    ReplyLinkOk aag r sender (capsOfState σ)
  don : ∀ sc, ts.tcbSchedContext = some sc → tr.tcbSchedContext = none → DonOk aag σ sender sc reply
  al : tr.tcbIpcBuffer.toNat % 2 ^ msgAlignBits = 0
  nw : ∀ p R sz dev md, tr.tcbIpcframe = .archObjectCap (.frameCap p R sz dev md) →
    p.toNat + 2 ^ pageBitsForSize sz ≤ 2 ^ 64

theorem recvTail_integrity (hm : aag.mayEditReadyQueues) (hp : PasRefined aag σ) {thread ep sender : ObjRef}
    {reply : Option ObjRef} {data : SenderPayload} {ts tr : Tcb}
    (H : RecvHyp aag thread ep sender reply data ts tr σ) {x : Unit × State Z}
    (h : x ∈ ((recvTail thread sender ep reply : SMonad Z Unit) σ).1) : Integrity aag σ x.2 ∧ PasRefined aag x.2 := by
  let B : Set ObjRef := {a | a ∈ authIpcBuffers σ thread ∧ (aag.objAbs thread, .write, aag.objAbs a) ∈ aag.policy}
  have k0 : SendK aag σ sender B σ := SendK.start hp H.snd
  have hsync : (aag.objAbs sender, .syncSend, aag.objAbs ep) ∈ aag.policy :=
    hp.objs _ _ _ (.threadSt sender ep ts.tcbState .syncSend (by unfold tcbStates tcbOf; rw [H.snd]; rfl)
      (by rw [H.st]; exact Or.inl rfl))
  unfold recvTail at h
  obtain ⟨⟨u1, s1⟩, h1, h2⟩ := bind_mem h
  have dq : SendK aag σ sender B s1 ∧ ∀ q ko, (∀ e, ko ≠ .endpoint e) → σ.kheap q = some ko → s1.kheap q = some ko := by
    unfold tcbEpDequeue at h1
    obtain ⟨⟨e0, a1⟩, b1, c1⟩ := bind_mem h1
    obtain ⟨hk, es⟩ := getSimpleKo_val KernelObject.endpoint b1
    simp only at hk es
    rw [es] at c1
    obtain ⟨⟨q0, a2⟩, b2, c2⟩ := bind_mem c1
    have e2 : a2 = σ := (Prod.mk.inj (pure_mem b2)).2
    rw [e2] at c2
    obtain ⟨⟨u2, a3⟩, b3, c3⟩ := bind_mem c2
    have e3 : a3 = σ := (Prod.mk.inj (assert_memS b3).2).2
    rw [e3] at c3
    obtain ⟨⟨q1, a4⟩, b4, c4⟩ := bind_mem c3
    have e4 : a4 = σ := (Prod.mk.inj (pure_mem b4)).2
    rw [e4] at c4
    obtain ⟨⟨new, a5⟩, b5, c5⟩ := bind_mem c4
    have e5 : a5 = σ := (Prod.mk.inj (pure_mem b5)).2
    rw [e5] at c5
    change (u1, s1) ∈ ((setSimpleKo KernelObject.endpoint ep new : SMonad Z Unit) σ).1 at c5
    have hpas := (IV.setEndpoint_auth (Z := Z) hm ep new (a := .receive) (by simp)
      ⟨aag.subject, rfl, H.recv⟩ σ hp _ c5).2
    obtain ⟨old, hold, ex⟩ := setSimpleKo_val KernelObject.endpoint c5
    have ex2 : s1 = updHeap σ ep (.endpoint new) := (Prod.mk.inj ex).2
    have hep : ep ≠ sender := by intro e; have := H.snd; rw [← e, hold] at this; cases this
    refine ⟨?_, fun q ko hn hq => ?_⟩
    · have hpas' : PasRefined aag (updHeap σ ep (.endpoint new)) := ex2 ▸ hpas
      rw [ex2]
      exact k0.write hm hold trivial trivial (fun _ => rfl) rfl hpas' (fun e => absurd e hep)
        (fun _ => IntegrityAtomic.ep old new .receive aag.subject (by simp) rfl H.recv)
    · have hne : q ≠ ep := by
        intro e
        rw [e, hold] at hq
        cases hq
        exact hn _ rfl
      rw [ex2, updHeap_ne hne]
      exact hq
  obtain ⟨k1, keep1⟩ := dq
  have hs1 : s1.kheap sender = some (.tcb ts) := keep1 _ _ (fun _ e => by cases e) H.snd
  have hr1 : s1.kheap thread = some (.tcb tr) := keep1 _ _ (fun _ e => by cases e) H.rcv
  obtain ⟨⟨rs, s2⟩, h3, h4⟩ := bind_mem h2
  obtain ⟨t3, ht3, e3⟩ := threadGet_mem h3
  rw [hs1] at ht3
  cases ht3
  have ers : rs = .blockedOnSend ep data := (Prod.mk.inj e3).1.trans H.st
  have es2 : s2 = s1 := (Prod.mk.inj e3).2
  rw [ers, es2] at h4
  dsimp only at h4
  have h6 : x ∈ ((doIpcTransfer sender (some ep) data.senderBadge data.senderCanGrant thread >>= fun _ =>
      getTcbObjRef Tcb.tcbSchedContext sender >>= fun scPtr =>
      ifSporadicCurScAssertRefillUnblockCheck scPtr >>= fun _ =>
      threadGet Tcb.tcbFault sender >>= fun fault =>
      if data.senderIsCall ∨ fault ≠ none then
        if (data.senderCanGrant ∨ data.senderCanGrantReply) ∧ reply ≠ none then
          getTcbObjRef Tcb.tcbSchedContext sender >>= fun senderSc =>
          pure (decide (senderSc ≠ none ∧ ¬(fault.elim false isTimeoutFault = true))) >>= fun donate =>
          Fl4SpecA64.replyPush sender thread (the reply) donate
        else setThreadState sender .inactive
      else setThreadState sender .running >>= fun _ => possibleSwitchTo sender : SMonad Z Unit) s1).1 := by
    first
      | exact h4
      | (obtain ⟨⟨d, a3⟩, b3, c3⟩ := bind_mem h4
         have e5 : (d, a3) = (data, s1) := pure_mem b3
         rw [(Prod.mk.inj e5).1, (Prod.mk.inj e5).2] at c3
         exact c3)
  obtain ⟨⟨u7, sT⟩, h7, h8⟩ := bind_mem h6
  -- the transfer into the receiver
  have xf : ∃ σ1, FrameC s1 σ1 ∧ XferA thread B σ1 sT := by
    rw [H.noGrant] at h7
    unfold doIpcTransfer at h7
    obtain ⟨⟨rbuf, a1⟩, b1, c1⟩ := bind_mem h7
    obtain ⟨ea, hbuf⟩ := lookupIpcBuffer_recv k1.pas b1 hr1 H.al H.nw
    simp only at ea hbuf
    rw [ea] at c1
    have hauth : authIpcBuffers s1 thread = authIpcBuffers σ thread := by
      unfold authIpcBuffers tcbOf
      rw [hr1, H.rcv]
    have hB : ∀ b, rbuf = some b → b.toNat + 2 ^ msgAlignBits ≤ 2 ^ 64 ∧ ptrRange b msgAlignBits ⊆ B := by
      intro b hb
      obtain ⟨w, sub, wr⟩ := hbuf b hb
      exact ⟨w, fun a ha => ⟨hauth ▸ sub ha, wr a ha⟩⟩
    obtain ⟨⟨fault, a2⟩, b2, c2⟩ := bind_mem c1
    have ea2 : a2 = s1 := (inferInstance : IsRO (threadGet (Z := Z) Tcb.tcbFault sender)).ro s1 _ b2
    rw [ea2] at c2
    cases fault with
    | none =>
      obtain ⟨⟨sbuf, a3⟩, b3, c3⟩ := bind_mem c2
      have ea3 : a3 = s1 := (lookupIpcBuffer_ro (Z := Z) false sender).ro s1 _ b3
      rw [ea3] at c3
      exact ⟨s1, FrameC.refl _, doNormalTransfer_noGrant hB c3⟩
    | some f => exact doFaultTransfer_xfer hB c2
  obtain ⟨σ1, f1, X⟩ := xf
  have kT : SendK aag σ sender B sT := (k1.fc hm f1).xferOwn hm H.ne H.own X
  have xkeep : ∀ q ko, q ≠ thread → σ1.kheap q = some ko → sT.kheap q = some ko := by
    intro q ko hq hk
    rcases X.heap with e | ⟨t, r', _, e⟩
    · rw [e]; exact hk
    · rw [e, Function.update_of_ne hq]; exact hk
  have hsT : sT.kheap sender = some (.tcb ts) :=
    xkeep _ _ (Ne.symm H.ne) (f1.keep_obj hs1 (fun _ _ e => by cases e))
  have hrT : ∃ regs, sT.kheap thread = some (.tcb { tr with tcbArch := setRegs tr.tcbArch regs }) := by
    have h0 := f1.keep_obj hr1 (fun _ _ e => by cases e)
    rcases X.heap with e | ⟨t, regs, ht, e⟩
    · exact ⟨tr.tcbArch.tcbContext.userRegs, by rw [e]; exact h0⟩
    · rw [h0] at ht
      cases ht
      exact ⟨regs, by rw [e, Function.update_self]⟩
  obtain ⟨regs, hrT⟩ := hrT
  obtain ⟨⟨scPtr, s3⟩, h9, h10⟩ := bind_mem h8
  have e9 : s3 = sT := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext sender)).ro sT _ h9
  rw [e9] at h10
  obtain ⟨⟨u8, s4⟩, h11, h12⟩ := bind_mem h10
  have f4 := (inferInstance : IsFC (ifSporadicCurScAssertRefillUnblockCheck (Z := Z) scPtr)).fc _ _ h11
  have k4 := kT.fc hm f4
  have hs4 : s4.kheap sender = some (.tcb ts) := f4.keep_obj hsT (fun _ _ e => by cases e)
  have hr4 := f4.keep_obj hrT (fun _ _ e => by cases e)
  obtain ⟨⟨fault, s5⟩, h13, h14⟩ := bind_mem h12
  obtain ⟨t5, ht5, e5⟩ := threadGet_mem h13
  rw [hs4] at ht5
  cases ht5
  have efault : fault = ts.tcbFault := (Prod.mk.inj e5).1
  have es5 : s5 = s4 := (Prod.mk.inj e5).2
  rw [es5, efault] at h14
  -- close: one `tcbReceive` step for the sender
  have hsb : sendBlockedOn ep ts.tcbState := by rw [H.st]; exact rfl
  have hauthR : aag.hasAuthTo {aag.subject} .receive ep := ⟨aag.subject, rfl, H.recv⟩
  have close : ∀ (sf : State Z) (st : ThreadState) (sc' : Option ObjRef), SendK aag σ sender B sf →
      sf.kheap sender = some (.tcb { ts with tcbState := st, tcbSchedContext := sc' }) →
      (st = .running ∨ (st = .inactive ∧ (callBlocked ep ts.tcbState ∨ ts.tcbFault ≠ none)) ∨
        (awaitingReply st ∧ (allowedCallBlocked ep ts.tcbState ∨ ts.tcbFault ≠ none))) →
      (sc' = ts.tcbSchedContext ∨ (sc' = none ∧ (callBlocked ep ts.tcbState ∨ ts.tcbFault ≠ none))) →
      Integrity aag σ sf ∧ PasRefined aag sf := by
    intro sf st sc' kf hf hst hsc
    refine ⟨?_, kf.pas⟩
    refine kf.hold.close hm H.snd hf (fun _ => rfl)
      (Relation.ReflTransGen.single (IntegrityAtomic.tcbReceive ts ep st sc' hst hsb hauthR hsc)) (fun a => ?_)
    by_cases ha : a ∈ B
    swap
    · exact .orefl (kf.mem a ha).symm
    refine .write ⟨aag.subject, rfl, ?_⟩
    rw [← H.own]
    exact ha.2
  have callb : data.senderIsCall = true → callBlocked ep ts.tcbState := fun e => ⟨data, H.st, e⟩
  by_cases hc : (data.senderIsCall : Prop) ∨ ts.tcbFault ≠ none
  · rw [if_pos hc] at h14
    have hcb : callBlocked ep ts.tcbState ∨ ts.tcbFault ≠ none := hc.imp callb id
    by_cases hc2 : ((data.senderCanGrant : Prop) ∨ (data.senderCanGrantReply : Prop)) ∧ reply ≠ none
    · rw [if_pos hc2] at h14
      have hgr : data.senderCanGrantReply = true := by
        rcases hc2.1 with e | e
        · rw [H.noGrant] at e; cases e
        · exact e
      have hacb : allowedCallBlocked ep ts.tcbState ∨ ts.tcbFault ≠ none :=
        hc.imp (fun e => ⟨data, H.st, e, Or.inr hgr⟩) id
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hc2.2
      obtain ⟨⟨senderSc, s6⟩, a1, a2⟩ := bind_mem h14
      have e6 : s6 = s4 := (inferInstance : IsRO (getTcbObjRef (Z := Z) Tcb.tcbSchedContext sender)).ro s4 _ a1
      rw [e6] at a2
      obtain ⟨⟨donate, s7⟩, a3, a4⟩ := bind_mem a2
      have e7 : s7 = s4 := (Prod.mk.inj (pure_mem a3)).2
      rw [e7, hr] at a4
      change x ∈ ((Fl4SpecA64.replyPush sender thread r donate : SMonad Z Unit) s4).1 at a4
      have hro : aag.objAbs r = aag.subject := H.replyOwn r hr
      have hsubr : aag.objAbs r ∈ ({aag.subject} : Set L) := by rw [hro]; rfl
      have hlk : ReplyLinkOk aag r sender (capsOfState σ) := H.link r hr hc hgr
      obtain ⟨kf, res⟩ := k4.replyPush hm (c := sender) (d := thread) (fun e => absurd rfl e) (fun _ => H.own)
        (Ne.symm H.ne) hlk (fun e => absurd rfl e) (fun _ => IntegrityAtomic.lrefl _ _ hsubr)
        (fun _ _ _ _ => IntegrityAtomic.lrefl _ _ hsubr) hs4 hr4
        (fun sc hsc hnone _ => by
          have hnone' : tr.tcbSchedContext = none := hnone
          have D := H.don sc hsc hnone'
          have h1 : (aag.objAbs sc, .schedBind, aag.objAbs sender) ∈ aag.policy :=
            hp.objs _ _ _ (.tcbSc sender sc ⟨ts, by unfold tcbOf; rw [H.snd], hsc⟩)
          have h2 : (aag.objAbs sc, .schedBind, aag.subject) ∈ aag.policy :=
            hp.wf.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ hsync H.recv h1
          refine ⟨?_, h2, by rw [H.own]; exact h2, by rw [hro]; exact h2⟩
          -- the link facts at the state of the push
          obtain ⟨s, n, hsck, hh, hhd⟩ := D.sc
          have hsct : sc ≠ thread := by intro e; rw [e, H.rcv] at hsck; cases hsck
          have hsc1 : s1.kheap sc = some (.schedContext s n) := keep1 _ _ (fun _ e => by cases e) hsck
          obtain ⟨s', hsc1', ce1⟩ := f1.keep_sc hsc1
          have hscT : sT.kheap sc = some (.schedContext s' n) := xkeep _ _ hsct hsc1'
          obtain ⟨s'', hsc4, ce4⟩ := f4.keep_sc hscT
          have ce := ce1.trans ce4
          refine ⟨⟨ts, hs4, hsc⟩, s'', n, hsc4, ce.2.2.1.trans hh, fun r0 rs e => ?_⟩
          rw [ce.2.2.2.2.2.2.1] at e
          obtain ⟨hne0, ro0, hr0, h0⟩ := hhd r0 rs e
          rw [hr] at hne0
          have h0t : r0 ≠ thread := by intro e'; rw [e', H.rcv] at hr0; cases hr0
          have hr01 : s1.kheap r0 = some (.reply ro0) := keep1 _ _ (fun _ e => by cases e) hr0
          exact ⟨hne0, ro0, f4.keep_obj (xkeep _ _ h0t (f1.keep_obj hr01 (fun _ _ e => by cases e)))
            (fun _ _ e => by cases e), h0⟩) a4
      rcases res with ⟨hc4, _⟩ | ⟨sc, _, _, _, hc4, _⟩
      · exact close _ (.blockedOnReply r) ts.tcbSchedContext kf hc4 (Or.inr (Or.inr ⟨trivial, hacb⟩)) (Or.inl rfl)
      · exact close _ (.blockedOnReply r) none kf hc4 (Or.inr (Or.inr ⟨trivial, hacb⟩)) (Or.inr ⟨rfl, hcb⟩)
    · rw [if_neg hc2] at h14
      obtain ⟨t7, ht7, kf, f⟩ := k4.setState hm (st := .inactive) rfl h14 (fun e => absurd rfl e)
      rw [hs4] at ht7
      cases ht7
      exact close _ .inactive ts.tcbSchedContext kf (f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e))
        (Or.inr (Or.inl ⟨rfl, hcb⟩)) (Or.inl rfl)
  · rw [if_neg hc] at h14
    obtain ⟨⟨u9, s6⟩, a1, a2⟩ := bind_mem h14
    obtain ⟨t7, ht7, k6, f⟩ := k4.setState hm (st := .running) rfl a1 (fun e => absurd rfl e)
    rw [hs4] at ht7
    cases ht7
    have f8 := (inferInstance : IsFC (possibleSwitchTo (Z := Z) sender)).fc _ _ a2
    exact close _ .running ts.tcbSchedContext (k6.fc hm f8)
      (f8.keep_obj (f.keep_obj (updHeap_eq _ _) (fun _ _ e => by cases e)) (fun _ _ e => by cases e))
      (Or.inl rfl) (Or.inl rfl)

end

end Fl4ProofsA64.P4
