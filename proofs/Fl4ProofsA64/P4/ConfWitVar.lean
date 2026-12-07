/-
P4 (DESIGN.md §9), confidentiality **the unified witness family: the variants** (`P4/ConfWitFam`). Concrete members of the family for
each branch of the stitched tops, with `FamOk`/`FamQ` (so `PasRefined`, `AcInvQcapA` and `EpCapPre`), the branch predicates of the
tops at both states of a pair, and the pair facts. Replaces the states `pW`, `qW` (`P4/ConfSendPartnerWit`, `P4/ConfRecvPartnerWit`,
`P4/ConfTopWit`) and `iW` (`P4/ConfIpcInvWit`, `P4/ConfTopInv`). No premises.
-/
import Fl4ProofsA64.P4.ConfWitFam
import Fl4ProofsA64.P4.ConfSendTop
import Fl4ProofsA64.P4.ConfRecvTop

namespace Fl4ProofsA64.P4

open Fl4AcBase Fl4SpecA64 Fl4Spec Fl4ProofsA64.P3.Notif Fl4ProofsA64.P3.Endp
open Classical

noncomputable section

/-- The base member: an idle endpoint, a running subject thread, an inactive partner thread, a free Reply object. -/
def fBase (o : Notification) : WFam :=
  { n0 := o, t1 := tcbF .running none, ep := .idleEP, rp := defaultReply, t5 := tcbF .inactive none, n6 := nIdle }

def rcvSt (r : Option ObjRef) : ThreadState := .blockedOnReceive 2 r { receiverCanGrant := false }

/-- A receiver `5` waiting at the endpoint; its Reply object (`r = some 3`) links it. -/
def fSend (r : Option ObjRef) (o : Notification) : WFam :=
  { fBase o with ep := .recvEP [5], t5 := tcbF (rcvSt r) none, rp := { replyTcb := some 5, replySc := none } }

/-- A sender `5` with payload `pl` waiting at the endpoint, Reply object `3` free. -/
def fRecv (pl : SenderPayload) (o : Notification) : WFam :=
  { fBase o with ep := .sendEP [5], t5 := tcbF (.blockedOnSend 2 pl) none }

/-- The subject's thread is bound to the active notification `6`. -/
def fBound (o : Notification) : WFam :=
  { fBase o with t1 := tcbF .running (some 6), n6 := ⟨.activeNtfn 9, none, none⟩ }

theorem wt_run {bn : Option ObjRef} (h : ∀ n, bn = some n → n ≠ 0) : WitTcb (tcbF .running bn) :=
  witTcb_of (stAuth_none (Or.inl rfl)) (fun h => nomatch h) (fun _ _ _ h => nomatch h) h

theorem wt_inact : WitTcb (tcbF .inactive none) :=
  witTcb_of (stAuth_none (Or.inr (Or.inl rfl))) (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)

theorem wt_recv {r : Option ObjRef} (hr : ∀ r', r = some r' → r' ≠ 0) (pl : ReceiverPayload) :
    WitTcb (tcbF (.blockedOnReceive 2 r pl) none) :=
  witTcb_of (stAuth_recv (by decide) r pl) (fun h => nomatch h)
    (fun ep r' pl' h => by
      simp only [ThreadState.blockedOnReceive.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact hr _ rfl)
    (fun _ h => nomatch h)

theorem wt_send (pl : SenderPayload) : WitTcb (tcbF (.blockedOnSend 2 pl) none) :=
  witTcb_of (stAuth_send (by decide) pl) (fun h => nomatch h) (fun _ _ _ h => nomatch h) (fun _ h => nomatch h)

theorem fBase_ok (o : Notification) (ho : o.ntfnSc = none) : FamOk (fBase o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun _ h => nomatch h), t5 := wt_inact, nw1 := (fun h => nomatch h), nw5 := (fun h => nomatch h),
    rp := rfl, rpt := (fun _ h => nomatch h) }

theorem fSend_ok (r : Option ObjRef) (hr : ∀ r', r = some r' → r' ≠ 0) (o : Notification) (ho : o.ntfnSc = none) :
    FamOk (fSend r o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun _ h => nomatch h), t5 := wt_recv hr _, nw1 := (fun h => nomatch h),
    nw5 := (fun h => nomatch h), rp := rfl, rpt := fun t h => by simp only [fSend, Option.some.injEq] at h; subst h; decide }

theorem fRecv_ok (pl : SenderPayload) (o : Notification) (ho : o.ntfnSc = none) : FamOk (fRecv pl o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun _ h => nomatch h), t5 := wt_send pl, nw1 := (fun h => nomatch h),
    nw5 := (fun h => nomatch h), rp := rfl, rpt := (fun _ h => nomatch h) }

theorem fBound_ok (o : Notification) (ho : o.ntfnSc = none) : FamOk (fBound o) :=
  { n0 := ho, n6 := rfl, t1 := wt_run (fun n h => by simp only [Option.some.injEq] at h; subst h; decide), t5 := wt_inact,
    nw1 := (fun h => nomatch h), nw5 := (fun h => nomatch h), rp := rfl, rpt := (fun _ h => nomatch h) }

theorem fBase_q (o : Notification) : FamQ (fBase o) := ⟨fun u hu => by simp [fBase, Endpoint.epQueue] at hu⟩

theorem fSend_q (r : Option ObjRef) (o : Notification) : FamQ (fSend r o) :=
  ⟨fun u hu => by
    simp only [fSend, fBase, Endpoint.epQueue, List.mem_singleton] at hu
    subst hu
    exact ⟨rfl, r, _, rfl⟩⟩

theorem fRecv_q (pl : SenderPayload) (o : Notification) : FamQ (fRecv pl o) :=
  ⟨fun u hu => by
    simp only [fRecv, fBase, Endpoint.epQueue, List.mem_singleton] at hu
    subst hu
    exact ⟨rfl, pl, rfl⟩⟩

theorem fBound_q (o : Notification) : FamQ (fBound o) := ⟨fun u hu => by simp [fBound, fBase, Endpoint.epQueue] at hu⟩

/-! ### The branch predicates of the tops at the family states -/

def plP : SenderPayload := { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := false, senderIsCall := false }
def clP : SenderPayload := { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := true, senderIsCall := true }
def cnP : SenderPayload := { senderBadge := 7, senderCanGrant := false, senderCanGrantReply := false, senderIsCall := true }

theorem ntfn_ok {o : Notification} (ho : o = nIdle ∨ o = nAct) : o.ntfnSc = none := by rcases ho with rfl | rfl <;> rfl

theorem gF_peer (y : ObjRef) (hy : y ≠ 0) : EpPeer (wAag gF ExL.lo) y 2 :=
  ⟨.syncSend, Or.inl rfl, by simp [wAag, gF] <;> exact hy⟩

theorem gF_canRead {x : ObjRef} (hx : x ≠ 0) : (wAag gF ExL.lo).canRead x := by
  show SubjectReads gF ExL.lo ((wAag gF ExL.lo).objAbs x)
  have e : (wAag gF ExL.lo).objAbs x = ExL.lo := if_neg hx
  rw [e]; exact .lrefl

theorem gF_own : (wAag gF ExL.lo).objAbs (1 : ObjRef) = (wAag gF ExL.lo).subject := by simp [wAag]

theorem k1_of (f : WFam) : (jS f).kheap 1 = some (.tcb f.t1) := by simp [jS_kheap, jK]
theorem k2_of (f : WFam) : (jS f).kheap 2 = some (.endpoint f.ep) := by simp [jS_kheap, jK]
theorem k3_of (f : WFam) : (jS f).kheap 3 = some (.reply f.rp) := by simp [jS_kheap, jK]
theorem k5_of (f : WFam) : (jS f).kheap 5 = some (.tcb f.t5) := by simp [jS_kheap, jK]
theorem k6_of (f : WFam) : (jS f).kheap 6 = some (.notification f.n6) := by simp [jS_kheap, jK]

theorem fSend_head (r : Option ObjRef) (o : Notification) : RecvHead 1 2 5 false r (jS (fSend r o)) := by
  refine ⟨⟨[], k2_of _⟩, ⟨by decide, _, _, k1_of _, k5_of _, rfl, ?_, Or.inl rfl⟩, fun x h => ?_⟩
  · simp [ipcBufOfA, fSend, fBase, tcbF, defaultTcb]
  · rw [k5_of] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h
    exact ⟨⟨_, rfl⟩, rfl⟩

theorem fSend_call (o : Notification) : CallHead 1 2 5 3 false (jS (fSend (some 3) o)) where
  toRecvHead := fSend_head (some 3) o
  reply := ⟨{ replyTcb := some 5, replySc := none }, k3_of _, rfl⟩

theorem fRecv_head (pl : SenderPayload) (hg : pl.senderCanGrant = false) (o : Notification) :
    SendHead 1 2 5 pl (jS (fRecv pl o)) := by
  refine ⟨⟨[], k2_of _⟩, ⟨by decide, _, _, k5_of _, k1_of _, rfl, ?_, Or.inl hg⟩, fun x h => ?_, fun x h => ?_⟩
  · simp [ipcBufOfA, fRecv, fBase, tcbF, defaultTcb]
  · rw [k5_of] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  · rw [k1_of] at h
    simp only [Option.some.injEq, KernelObject.tcb.injEq] at h
    subst h
    exact Or.inl rfl

theorem fRecv_call (pl : SenderPayload) (hg : pl.senderCanGrant = false) (o : Notification) :
    CallWait 1 2 5 3 pl (jS (fRecv pl o)) where
  toSendHead := fRecv_head pl hg o
  reply := ⟨defaultReply, k3_of _, rfl⟩

theorem fBase_wait (o : Notification) : EpWaitPre (wAag gF ExL.lo) 1 2 (jS (fBase o)) where
  thread := ⟨_, k1_of _⟩
  peer := gF_peer 1 (by decide)
  ep := ⟨.idleEP, k2_of _, fun y hy => by simp [Endpoint.epQueue] at hy⟩

theorem fBase_nr (o : Notification) : NoReceiver 2 (jS (fBase o)) := fun q h => by
  rw [k2_of] at h; simp only [Option.some.injEq, KernelObject.endpoint.injEq] at h; subst h; exact Or.inl rfl

theorem fBase_ns (o : Notification) : NoSender 2 (jS (fBase o)) := fun q h => by
  rw [k2_of] at h; simp only [Option.some.injEq, KernelObject.endpoint.injEq] at h; subst h; exact Or.inl rfl

theorem fBase_quiet (o : Notification) : NtfnQuiet 1 (jS (fBase o)) := fun x h => by
  rw [k1_of] at h; simp only [Option.some.injEq, KernelObject.tcb.injEq] at h; subst h; exact Or.inl rfl

theorem fBound_active (o : Notification) : BoundActive 1 2 6 (jS (fBound o)) where
  thread := ⟨_, k1_of _, rfl, rfl⟩
  ep := ⟨.idleEP, k2_of _⟩
  ntfn := ⟨_, 9, k6_of _, rfl, rfl⟩

theorem fBound_edge : BoundEdge (wAag gF ExL.lo) 1 6 := ⟨rfl, rfl⟩

theorem fBase_reply_wait (o : Notification) : EpWaitReplyPre (wAag gF ExL.lo) 1 2 3 (jS (fBase o)) where
  toEpWaitPre := fBase_wait o
  reply := ⟨_, k3_of _⟩

/-- Every branch of the stitched tops, at both states of a pair: `PasRefined`, `AcInvQcapA` and `EpCapPre` come with the state. -/
theorem tops_wit (o : Notification) :
    SendPre (wAag gF ExL.lo) 1 2 true false false false (jS (fSend none o)) ∧                 -- plain Send
    SendPre (wAag gF ExL.lo) 1 2 true true false true (jS (fSend (some 3) o)) ∧                 -- Call, GrantReply
    SendPre (wAag gF ExL.lo) 1 2 true true false false (jS (fSend none o)) ∧                   -- Call, no grant, no Reply object
    SendPre (wAag gF ExL.lo) 1 2 true true false false (jS (fSend (some 3) o)) ∧               -- Call, no grant, linked
    SendPre (wAag gF ExL.lo) 1 2 true false false false (jS (fBase o)) ∧                       -- blocking, no receiver
    RecvPre (wAag gF ExL.lo) 1 2 true (jS (fRecv plP o)) ∧                                     -- plain Send waiting
    RecvPre (wAag gF ExL.lo) 1 2 true (jS (fRecv clP o)) ∧                                     -- Call waiting, no Reply cap
    RecvReplyPre (wAag gF ExL.lo) 1 2 3 (jS (fRecv clP o)) ∧                                   -- Call, GrantReply, Reply cap
    RecvReplyPre (wAag gF ExL.lo) 1 2 3 (jS (fRecv cnP o)) ∧                                   -- Call, no grant, Reply cap
    RecvPre (wAag gF ExL.lo) 1 2 true (jS (fBase o)) ∧                                         -- blocking, no sender
    RecvReplyPre (wAag gF ExL.lo) 1 2 3 (jS (fBase o)) ∧                                       -- Reply cap, no sender
    RecvPre (wAag gF ExL.lo) 1 2 true (jS (fBound o)) ∧                                        -- bound active notification
    RecvReplyPre (wAag gF ExL.lo) 1 2 3 (jS (fBound o)) := by
  have p5 := gF_peer 5 (by decide)
  have pa : PartA (wAag gF ExL.lo) 1 2 false (jS (fSend none o)) := ⟨5, fSend_head none o, p5⟩
  have pb : PartB (wAag gF ExL.lo) 1 2 false (jS (fSend (some 3) o)) := ⟨(5, 3), fSend_call o, p5⟩
  refine ⟨Or.inl pa, Or.inl pb, Or.inl (show PartA (wAag gF ExL.lo) 1 2 false _ ∨ PartB (wAag gF ExL.lo) 1 2 false _ from Or.inl pa),
    Or.inl (show PartA (wAag gF ExL.lo) 1 2 false (jS (fSend (some 3) o)) ∨ PartB (wAag gF ExL.lo) 1 2 false _ from
      Or.inr pb),
    Or.inr (Or.inl ⟨rfl, fBase_wait o, fBase_nr o⟩),
    Or.inl (Or.inl ⟨(5, plP), fRecv_head plP rfl o, p5⟩), Or.inl (Or.inl ⟨(5, clP), fRecv_head clP rfl o, p5⟩),
    Or.inl (Or.inl ⟨(5, clP), fRecv_call clP rfl o, rfl, p5⟩), Or.inl (Or.inl ⟨(5, cnP), fRecv_call cnP rfl o, rfl, p5⟩),
    Or.inl (Or.inr (Or.inl ⟨rfl, fBase_wait o, fBase_ns o, fBase_quiet o⟩)),
    Or.inl (Or.inr ⟨fBase_reply_wait o, fBase_ns o, fBase_quiet o, fun y h => by
      rw [k3_of] at h; simp only [Option.some.injEq, KernelObject.reply.injEq] at h; subst h; rfl⟩),
    Or.inr ⟨6, fBound_active o, fBound_edge⟩, Or.inr ⟨6, ⟨fBound_active o, fBound_edge⟩, _, k3_of _, rfl⟩⟩

/-- A state of the family: `PasRefined`, `AcInvQcapA` and `EpCapPre`. -/
theorem fam_pre {f : WFam} (h : FamOk f) (hq : FamQ f) :
    PasRefined (wAag gF ExL.lo) (jS f) ∧ AcInvQcapA (jS f) ∧ EpCapPre (wAag gF ExL.lo) 1 2 rwF (jS f) :=
  ⟨jS_refined h, (jS_witSt h).invQ (jS_witQ hq), jS_epCapPre h hq⟩

end

end Fl4ProofsA64.P4
